(* Interpreter for C4: a small language based on a 4-counter machine *)
(* author: Yu-Yang Lin *)
(* 11/03/2019 *)

(* Abstract Syntax *)
type nat = Z.t (* natural numbers of arbitrary size, never negative *)
let inc n = Z.succ n
let dec n = if Z.equal n Z.zero then n else Z.pred n
let char_of_nat n = Char.chr (Z.to_int (Z.extract (Z.pred n) 0 8))
let read_nat () = flush stdout; Z.of_int (try input_byte stdin + 1 with End_of_file -> 0)

type register = nat (* counters *)
type command = I    (* increments current register *)
             | D    (* decrements current register down to 0 *)
             | N    (* select next register, wrapping around *)
             | T    (* skip past matching J if current register is 0 *)
             | J    (* jump back to matching T if current register is not 0 *)
             | Out  (* write current register minus 1 as a byte, modulo 256 *)
             | In   (* read one byte plus 1 into current register, 0 at end of input *)
type program = command list
type counter_machine = (register   (* register 1 *)
                        * register (* register 2 *)
                        * register (* register 3 *)
                        * register (* register 4 *)
                        * program  (* new commands, default = whole program *)
                        * program) (* old commands, default = empty program *)

(* Operational Semantics *)
let nesting close x = if x = close then -1 else if x = T || x = J then 1 else 0
let rec seek close depth (src, dst) =
  match src with
  | [] -> ([], dst)
  | x::src' when x = close && depth = 0 -> (src', x::dst)
  | x::src' -> seek close (depth + nesting close x) (src', x::dst)

let transition ((r1,r2,r3,r4,new_prog,old_prog):counter_machine) :(counter_machine) =
  let zero = Z.equal r1 Z.zero in
  let fwd (n,o) = (r1,r2,r3,r4,n,o) and back (o,n) = (r1,r2,r3,r4,n,o) in
  match new_prog with
  | [] -> (r1,r2,r3,r4,new_prog,old_prog)
  | I::new_prog' -> (inc r1,r2,r3,r4,new_prog',I::old_prog)
  | D::new_prog' -> (dec r1,r2,r3,r4,new_prog',D::old_prog)
  | N::new_prog' -> (r2,r3,r4,r1,new_prog',N::old_prog)
  | T::new_prog' when zero -> fwd (seek J 0 (new_prog',T::old_prog))
  | T::new_prog' -> (r1,r2,r3,r4,new_prog',T::old_prog)
  | J::new_prog' when zero -> (r1,r2,r3,r4,new_prog',J::old_prog)
  | J::_ -> back (seek T 0 (old_prog,new_prog))
  | Out::new_prog' -> print_char (char_of_nat r1);(r1,r2,r3,r4,new_prog',Out::old_prog)
  | In::new_prog' -> let input = read_nat () in
                      (input,r2,r3,r4,new_prog',In::old_prog)

(* Toplevel *)
let rec run_machine config =
  match config with
  | (_,_,_,_,[],_) -> config
  | _ -> run_machine (transition config)

let explode s =
  let rec exp i l =
    if i < 0 then l else exp (i - 1) (s.[i] :: l) in
  exp (String.length s - 1) []

let lexer s =
  let ls = explode s in
  let rec parse_helper acc = function
    | [] -> List.rev acc
    | '+'::xs -> parse_helper (I::acc) xs
    | '-'::xs -> parse_helper (D::acc) xs
    | '>'::xs -> parse_helper (N::acc) xs
    | '['::xs -> parse_helper (T::acc) xs
    | ']'::xs -> parse_helper (J::acc) xs
    | '.'::xs -> parse_helper (Out::acc) xs
    | ','::xs -> parse_helper (In::acc) xs
    | _::xs -> parse_helper acc xs
  in parse_helper [] ls

let new_config prog = (Z.zero,Z.zero,Z.zero,Z.zero,prog,[])
let run_prog prog = run_machine (new_config prog)
let run s = run_prog (lexer s)
let run_cmd s = let _ = run_prog (lexer s) in ()

let read_file filename = In_channel.with_open_bin filename In_channel.input_all

let main () =
  try match Sys.argv with
    | [|_; "-e"; prog|] -> ignore (run prog)
    | [|_; file|] when file <> "-e" -> ignore (run (read_file file))
    | _ -> prerr_endline "usage: c4 <file_name> | c4 -e <program>"; exit 2
  with
  | Sys_error msg -> prerr_endline ("c4: " ^ msg); exit 1
  | e -> prerr_endline ("c4: " ^ Printexc.to_string e); exit 1

let _ = if not !Sys.interactive then main ()
