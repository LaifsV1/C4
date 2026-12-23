(* C4++: C4 with zero loops, zero tests and jumps. *)
type command = Op of char | Goto of char * Z.t

let parse s =
  let n = String.length s in
  let rec digits i =
    if i < n && s.[i] >= '0' && s.[i] <= '9' then digits (i+1) else i
  in
  let rec lex i acc =
    if i = n then Array.of_list (List.rev acc) else
    match s.[i] with
    | ('@' | '?' | '!') as c ->
        let j = digits (i+1) in
        if j > i+1 then
          let target = Z.of_string (String.sub s (i+1) (j-i-1)) in
          lex j (Goto (c,target)::acc)
        else if c = '@' then lex j (Op c::acc)
        else failwith (Printf.sprintf "missing address after %c at byte %d" c i)
    | c when String.contains "+->.,[](){}" c -> lex (i+1) (Op c::acc)
    | _ -> lex (i+1) acc
  in
  let p = lex 0 [] in
  let stack = Stack.create () and mate = Array.make (Array.length p) 0 in
  Array.iteri (fun i -> function
    | Op ('[' | '(' | '{' as c) -> Stack.push (c,i) stack
    | Op (']' | ')' | '}' as c) ->
        let open_c = match c with ']' -> '[' | ')' -> '(' | _ -> '{' in
        (match Stack.pop_opt stack with
         | Some (a,j) when a = open_c -> mate.(i) <- j; mate.(j) <- i
         | _ -> failwith (Printf.sprintf "unmatched %c at instruction %d" c i))
    | _ -> ()) p;
  if not (Stack.is_empty stack) then
    failwith (Printf.sprintf "unclosed block at instruction %d" (snd (Stack.top stack)));
  p, mate

let run source =
  let p, mate = parse source in
  let n = Array.length p in
  let len = Z.of_int n in
  let rec exec pc a b c d =
    if pc = n then a,b,c,d else
    let zero = Z.equal a Z.zero in
    let go j = exec j a b c d in
    match p.(pc) with
    | Op '+' -> exec (pc+1) (Z.succ a) b c d
    | Op '-' -> exec (pc+1) (if zero then a else Z.pred a) b c d
    | Op '>' -> exec (pc+1) b c d a
    | Op '.' -> print_char (Char.chr (Z.to_int (Z.extract (Z.pred a) 0 8))); go (pc+1)
    | Op ',' ->
        flush stdout;
        let v = try input_byte stdin + 1 with End_of_file -> 0 in
        exec (pc+1) (Z.of_int v) b c d
    | Op ('[' | '(' | '{' as ch) ->
        go (if (ch = '[') = zero then mate.(pc)+1 else pc+1)
    | Op (']' | ')') -> go mate.(pc)
    | Op '}' -> go (pc+1)
    | Op '@' -> go (Z.to_int (Z.rem a len))
    | Goto (ch,target) ->
        let take = ch = '@' || (ch = '!') = zero in
        if not take then go (pc+1)
        else go (if Z.geq target len then n else Z.to_int target)
    | Op _ -> assert false
  in exec 0 Z.zero Z.zero Z.zero Z.zero

let main () =
  try match Sys.argv with
    | [|_; "-e"; s|] -> ignore (run s)
    | [|_; path|] when path <> "-e" ->
        ignore (run (In_channel.with_open_bin path In_channel.input_all))
    | _ -> prerr_endline "usage: c4++ <file> | c4++ -e <program>"; exit 2
  with Sys_error msg | Failure msg -> prerr_endline ("c4++: " ^ msg); exit 1

let () = if not !Sys.interactive then main ()
