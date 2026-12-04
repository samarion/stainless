/-
Ported from SystemFR's `AssocList.v` (https://github.com/epfl-lara/SystemFR).
Association lists, with decidable equality on keys from `DecidableEq` instead of an
explicit `eq_dec` argument.
-/

namespace SystemFR

abbrev map (X Y : Type) := List (X × Y)

def support {X Y} : map X Y → List X
  | [] => []
  | (x, _) :: m => x :: support m

def range {X Y} : map X Y → List Y
  | [] => []
  | (_, y) :: m => y :: range m

def lookup {X Y} [DecidableEq X] : map X Y → X → Option Y
  | [], _ => none
  | (a, b) :: m, x => if a = x then some b else lookup m x

def fresh {X Y} (m : map X Y) (x : X) : Prop := x ∉ support m

def map_values {X Y Z} (f : Y → Z) : map X Y → map X Z
  | [] => []
  | (x, y) :: l => (x, f y) :: map_values f l

end SystemFR
