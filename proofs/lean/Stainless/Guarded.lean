/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Evaluation with the oracle's answers is evaluation

Evaluation with the oracle's own answers (`eval_with O O.answer`) is evaluation (`eval O`), as in
Inox (`inox/proofs/lean/Inox/Guarded.lean`), with the cases of Stainless's own expressions:
pattern matching, arrays and `choose`.
-/

namespace Stainless.Semantics

section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs := by
  rw [call_with, call]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O O.answer P g n f vs = apply O P g n f vs := by
  rw [apply_with.eq_def, apply.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O O.answer P g n env c tps vs = construct O P g n env c tps vs := by
  rw [construct_with, construct]
  simp only [call_with_answer hpred]


theorem eval_list_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_list_with O O.answer P g n env es = eval_list O P g n env es
  | [], _, env => by rw [eval_list_with, eval_list]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list, H e (by simp) env,
      eval_list_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bool_with O O.answer P g n env e = eval_bool O P g n env e := by rw [eval_bool_with, eval_bool, H]

theorem eval_int_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_int_with O O.answer P g n env e = eval_int O P g n env e := by rw [eval_int_with, eval_int, H]

theorem eval_rm_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_rm_with O O.answer P g n env e = eval_rm O P g n env e := by rw [eval_rm_with, eval_rm, H]

theorem eval_string_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_string_with O O.answer P g n env e = eval_string O P g n env e := by rw [eval_string_with, eval_string, H]

theorem eval_set_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_set_with O O.answer P g n env e = eval_set O P g n env e := by rw [eval_set_with, eval_set, H]

theorem eval_bag_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bag_with O O.answer P g n env e = eval_bag O P g n env e := by rw [eval_bag_with, eval_bag, H]

theorem eval_and_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_and_with O O.answer P g n env es = eval_and O P g n env es
  | [], _, env => by rw [eval_and_with, eval_and]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and, eval_bool_with_answer (H e (by simp)) env,
      eval_and_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_or_with O O.answer P g n env es = eval_or O P g n env es
  | [], _, env => by rw [eval_or_with, eval_or]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or, eval_bool_with_answer (H e (by simp)) env,
      eval_or_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries, hk.1, eval_int_with_answer hk.2]
    simp only [eval_bag_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries, hk.1, hk.2]
    simp only [eval_map_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]


theorem eval_array_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_array_with O O.answer P g n env e = eval_array O P g n env e := by rw [eval_array_with, eval_array, H]

theorem eval_index_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_index_with O O.answer P g n env e = eval_index O P g n env e := by rw [eval_index_with, eval_index, H]

theorem eval_entries_with_answer : ∀ (es : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_entries_with O O.answer P g n env es = eval_entries O P g n env es
  | [], _, env => by rw [eval_entries_with, eval_entries]
  | .ArrayEntry i e :: es, H, env => by
    rw [eval_entries_with, eval_entries, H i e (by simp) env,
      eval_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) env]

set_option maxHeartbeats 1000000 in
/-- Pattern matching with the oracle's answers is pattern matching, for the patterns whose
expressions are smaller than `s`. -/
theorem patterns_with_answer_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      match_pattern_with O O.answer P g n env v p = match_pattern O P g n env v p) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      match_any_with O O.answer P g n env v ps = match_any O P g n env v ps) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      match_patterns_with O O.answer P g n env vs ps = match_patterns O P g n env vs ps)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_with_answer_k s ih hpred k
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_bool_with O O.answer P g n env e = eval_bool O P g n env e :=
      fun e he => eval_bool_with_answer (ih e he)
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O O.answer P g n env es = eval_list O P g n env es := fun es hes =>
      eval_list_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern_with.eq_def, match_pattern.eq_def] <;>
        simp (disch := omega) only [hp, ha, hps, ih, hb, hL, call_with_answer hpred]
    · cases ps with
      | nil => rw [match_any_with, match_any]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any, hp p (by omega) (by omega) env v,
          ha rest (by omega) (by omega) env v]
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns.eq_def]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns.eq_def]
        simp (disch := omega) only [hp, hps]

theorem pattern_with_answer (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    match_pattern_with O O.answer P g n env v p = match_pattern O P g n env v p :=
  (patterns_with_answer_k s ih hpred (sizeOf p + 1)).1 p (by omega) hs env v

theorem cases_with_answer (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (none : Result Value) :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      eval_cases_with O O.answer P g n env v cs none = eval_cases O P g n env v cs none
  | [], _, env, v => by rw [eval_cases_with, eval_cases]
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases_with, eval_cases, pattern_with_answer s ih hpred pat (by omega) env v,
      cases_with_answer s ih hpred none rest (by omega) env v]
    cases gd with
    | none => simp (disch := omega) only [ih]
    | some e =>
      simp only [Option.some.sizeOf_spec] at hs
      simp (disch := omega) only [ih, eval_bool_with_answer (ih e (by omega))]

/-- One step of the induction on the fuel: evaluation at fuel `n` agrees where the oracles agree
up to `n` and evaluation agrees below `n`. -/
theorem eval_with_answer_step (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e) :
    ∀ e env, eval_with O O.answer P g n env e = eval O P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O O.answer P g n env es = eval_list O P g n env es := fun es hes =>
      eval_list_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O O.answer P g n env es = eval_and O P g n env es := fun es hes =>
      eval_and_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O O.answer P g n env es = eval_or O P g n env es := fun es hes =>
      eval_or_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
          (∀ env, eval_with O O.answer P g n env c = eval O P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es := fun es hes =>
      eval_bag_entries_with_answer es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es := fun es hes =>
      eval_map_entries_with_answer es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O O.answer P g n env e = eval_bool O P g n env e :=
      fun e he => eval_bool_with_answer (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O O.answer P g n env e = eval_int O P g n env e :=
      fun e he => eval_int_with_answer (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O O.answer P g n env e = eval_rm O P g n env e :=
      fun e he => eval_rm_with_answer (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O O.answer P g n env e = eval_string O P g n env e :=
      fun e he => eval_string_with_answer (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O O.answer P g n env e = eval_set O P g n env e :=
      fun e he => eval_set_with_answer (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O O.answer P g n env e = eval_bag O P g n env e :=
      fun e he => eval_bag_with_answer (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e := ih
    have harr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_array_with O O.answer P g n env e = eval_array O P g n env e :=
      fun e he => eval_array_with_answer (ih e he)
    have hidx : ∀ e : Expr, sizeOf e < s → ∀ env, eval_index_with O O.answer P g n env e = eval_index O P g n env e :=
      fun e he => eval_index_with_answer (ih e he)
    have hent : ∀ es : List ArrayEntry, sizeOf es < s → ∀ env,
        eval_entries_with O O.answer P g n env es = eval_entries O P g n env es := fun es hes =>
      eval_entries_with_answer es fun i e hm => ih e (by
        have := List.sizeOf_lt_of_mem hm; simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
    have hcs : ∀ cs : List MatchCase, sizeOf cs < s → ∀ none env v,
        eval_cases_with O O.answer P g n env v cs none = eval_cases O P g n env v cs none :=
      fun cs hcs none env v => cases_with_answer s ih hpred none cs hcs env v
    cases e <;> simp at hs <;> rw [eval_with, eval] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg, harr, hidx, hent, hcs,
        Oracle.answer,
        call_with_answer hpred, apply_with_answer hpred, construct_with_answer hpred]
    all_goals try rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    all_goals (split <;> first | rfl | (split; rfl; simp only [hpred (by omega)]))

end

theorem eval_with_answer_k {O : Oracle} {P : Program} {g : Bool} : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O O.answer P g n env e = eval O P g n env e
  | 0, _, hk => fun env e => eval_with_answer_step (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_answer_step (fun _ =>
    eval_with_answer_k k (n - 1) (by omega)) e env

/-- Evaluation with the oracle's answers is evaluation. -/
@[simp] theorem eval_with_answer {O : Oracle} (P : Program) (g : Bool) (n : Int) (env : Env) (e : Expr) :
    eval_with O O.answer P g n env e = eval O P g n env e :=
  eval_with_answer_k _ n (Nat.le_refl _) env e

theorem eval_with_answer_eq {O : Oracle} : eval_with O O.answer = eval O := by
  funext; simp

@[simp] theorem call_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs :=
  call_with_answer (fun _ => eval_with_answer P g _) f tps tenv vs

theorem call_with_answer_eq {O : Oracle} : call_with O O.answer = call O := by
  funext; simp

@[simp] theorem apply_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Value) (vs : List Value) :
    apply_with O O.answer P g n f vs = apply O P g n f vs :=
  apply_with_answer (fun _ => eval_with_answer P g _) f vs

theorem apply_with_answer_eq {O : Oracle} : apply_with O O.answer = apply O := by
  funext; simp


end Stainless.Semantics
