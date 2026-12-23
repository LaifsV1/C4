(* C2: two counters, four commands. Only jumps wrap. *)
let run source =
  let buf = Buffer.create (String.length source) in
  String.iter (function
    | ('+' | '-' | '>' | '@') as c -> Buffer.add_char buf c
    | _ -> ()) source;
  let p = Buffer.contents buf in
  let len = String.length p in
  let modulus = Z.of_int len in
  let rec exec pc x y =
    if pc = len then x, y else
    match p.[pc] with
    | '+' -> exec (pc+1) (Z.succ x) y
    | '-' -> exec (pc+1) (Z.max Z.zero (Z.pred x)) y
    | '>' -> exec (pc+1) y x
    | '@' -> exec (Z.to_int (Z.rem x modulus)) x y
    | _ -> assert false
  in exec 0 Z.zero Z.zero

let main () =
  try
    let source = match Sys.argv with
      | [|_; "-e"; s|] -> s
      | [|_; path|] when path <> "-e" -> In_channel.with_open_bin path In_channel.input_all
      | _ -> prerr_endline "usage: c2 <file> | c2 -e <program>"; exit 2
    in
    let x,y = run source in
    Printf.printf "%s %s\n" (Z.to_string x) (Z.to_string y)
  with Sys_error msg -> prerr_endline ("c2: " ^ msg); exit 1

let () = if not !Sys.interactive then main ()
