(* C2L: two counters with while-nonzero and while-zero loops. *)
let run p =
  let n = String.length p in
  let mate = Array.make n 0 and stack = Stack.create () in
  String.iteri (fun i c ->
    match c with
    | '[' | '(' -> Stack.push i stack
    | ']' | ')' ->
        (match Stack.pop_opt stack with
         | Some j when (p.[j] = '[') = (c = ']') -> mate.(i) <- j; mate.(j) <- i
         | _ -> failwith (Printf.sprintf "unmatched %c at byte %d" c i))
    | _ -> ()) p;
  if not (Stack.is_empty stack) then
    failwith (Printf.sprintf "unclosed loop at byte %d" (Stack.top stack));
  let rec exec pc x y =
    if pc = n then x, y else
    match p.[pc] with
    | '+' -> exec (pc+1) (Z.succ x) y
    | '-' -> exec (pc+1) (Z.max Z.zero (Z.pred x)) y
    | '>' -> exec (pc+1) y x
    | '[' | '(' ->
        let enter = (p.[pc] = '(') = Z.equal x Z.zero in
        exec (if enter then pc+1 else mate.(pc)+1) x y
    | ']' | ')' -> exec mate.(pc) x y
    | _ -> exec (pc+1) x y
  in exec 0 Z.zero Z.zero

let main () =
  try
    let source = match Sys.argv with
      | [|_; "-e"; s|] -> s
      | [|_; path|] when path <> "-e" -> In_channel.with_open_bin path In_channel.input_all
      | _ -> prerr_endline "usage: c2l <file> | c2l -e <program>"; exit 2
    in
    let x,y = run source in
    Printf.printf "%s %s\n" (Z.to_string x) (Z.to_string y)
  with Sys_error msg | Failure msg -> prerr_endline ("c2l: " ^ msg); exit 1

let () = if not !Sys.interactive then main ()
