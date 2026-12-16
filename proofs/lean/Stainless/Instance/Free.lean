/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Values
import Stainless.Canon

/-!
# The same up to type instantiation: free variables

Two expressions that are the same up to type instantiation have the same free variables, all in
scope (`er_free`).
-/

namespace Stainless.Instance
open Stainless.Semantics

theorem occ_append_types (x : Id) : ∀ (ts us : List Ty),
    occurs_free_types x (append_types ts us) = (occurs_free_types x ts || occurs_free_types x us)
  | [], us => by simp [append_types, occurs_free_types]
  | t :: ts, us => by
    simp only [append_types, occurs_free_types, occ_append_types x ts us, Bool.or_assoc]

mutual
/-- An erased type has no free variables. -/
theorem occ_erase (x : Id) : ∀ t : Ty, occurs_free_type x (erase t) = false
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => rfl
  | .TupleType ts => by simp only [erase, occurs_free_type]; exact occ_erase_all x ts
  | .SetType u => by simp only [erase, occurs_free_type]; exact occ_erase x u
  | .BagType u => by simp only [erase, occurs_free_type]; exact occ_erase x u
  | .ArrayType u => by simp only [erase, occurs_free_type]; exact occ_erase x u
  | .MapType u w => by simp only [erase, occurs_free_type, occ_erase x u, occ_erase x w, Bool.or_false]
  | .FunctionType ts u => by
    simp only [erase, occurs_free_type, occ_erase_all x ts, occ_erase x u, Bool.or_false]
  | .ADTType _ ts => by simp only [erase, occurs_free_type]; exact occ_erase_all x ts
  | .RefinementType _ u _ => by simp only [erase]; exact occ_erase x u
  | .PiType ps u => by
    simp only [erase, occurs_free_type, occ_erase_params x ps, occ_erase x u, Bool.or_false]
  | .SigmaType ps u => by
    simp only [erase, occurs_free_type, occ_append_types, occ_erase_params x ps, occurs_free_types,
      occ_erase x u, Bool.or_false]
theorem occ_erase_all (x : Id) : ∀ ts : List Ty, occurs_free_types x (erase_all ts) = false
  | [] => rfl
  | t :: ts => by
    simp only [erase_all, occurs_free_types, occ_erase x t, occ_erase_all x ts, Bool.or_false]
theorem occ_erase_params (x : Id) : ∀ ps : List Param, occurs_free_types x (erase_params ps) = false
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [erase_params, occurs_free_types, occ_erase x t, occ_erase_params x ps, Bool.or_false]
end

/-- The two sides have the same free variables. -/
def FO {α : Type} (occ : Id → α → Bool) (a b : α) : Prop := ∀ x, occ x a = occ x b

set_option maxHeartbeats 4000000 in
/-- Two expressions that are the same up to type instantiation have the same free variables. -/
theorem er_free {S : Scope} {tys₁ tys₂ : List TypeBinding} {e f : Expr}
    (h : ER S tys₁ e tys₂ f) : FO occurs_free e f := by
  apply ER.rec
    (t := h)
    (motive_1 := fun S _ a _ b _ => FO occurs_free_type a b)
    (motive_2 := fun S _ a _ b _ => FO occurs_free_types a b)
    (motive_3 := fun S _ a _ b _ => FO occurs_free_params a b ∧ param_ids a = param_ids b)
    (motive_4 := fun S _ a _ b _ => FO occurs_free a b)
    (motive_5 := fun S _ a _ b _ => FO occurs_free_exprs a b)
    (motive_6 := fun S _ a _ b _ => FO occurs_free_guard a b)
    (motive_7 := fun S _ a _ b _ => FO occurs_free_entries a b)
    (motive_8 := fun S _ a _ b _ => FO occurs_free_array_entries a b)
    (motive_9 := fun S _ a _ b _ => FO occurs_free_cases a b)
    (motive_10 := fun S _ a _ b _ => FO occurs_free_pattern a b ∧
      ∀ acc, pattern_ids a acc = pattern_ids b acc)
    (motive_11 := fun S _ a _ b _ => FO occurs_free_patterns a b ∧
      ∀ acc, patterns_ids a acc = patterns_ids b acc)
  all_goals
    intros
    try simp only [FO] at *
    repeat' apply And.intro
    all_goals
      intros
      try simp only [occurs_free, occurs_free_type, occurs_free_types, occurs_free_params,
        occurs_free_exprs, occurs_free_guard, occurs_free_entries, occurs_free_array_entries,
        occurs_free_cases, occurs_free_pattern, occurs_free_patterns, param_ids, pattern_ids,
        patterns_ids, Scope.bind, Scope.binds, Scope.none, Scope.all] at *
      try simp_all [occ_erase]
    all_goals first
      | (rename_i he _ ih x; rw [← ih x, ← he]; exact occ_erase _ _)
      | (rename_i he _ ih x; rw [← he]; exact occ_erase _ _)

theorem lookup_sort_trim_not {e : Expr} {x : Id} (hx : occurs_free x e = false) (l : List Binding) :
    lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
  Canon.lookup_not_mem fun v hm => by
    have := ((Canon.mem_trim e [] l x v).1 (Canon.mem_sort.mp hm)).1
    rw [hx] at this; cases this

/-- What two expressions that are the same up to type instantiation capture of environments that
give such values to the variables in scope gives such values to them. -/
theorem VRT.capture {S : Scope} {v1 v2 : List Binding} {tys₁ tys₂ : List TypeBinding} {e f : Expr}
    (hr : VRT S v1 v2) (h : ER S tys₁ e tys₂ f) :
    VRT S (sort_bindings (trim_vars e [] v1)) (sort_bindings (trim_vars f [] v2)) := by
  intro x hx
  cases ho : occurs_free x e
  · rw [lookup_sort_trim_not ho, lookup_sort_trim_not ((er_free h x) ▸ ho)]; exact .stuck
  · rw [Canon.lookup_sort_trim ho, Canon.lookup_sort_trim ((er_free h x) ▸ ho)]; exact hr x hx

end Stainless.Instance
