/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Equivalent
import Stainless.Founded

/-!
# Equivalent questions

Two questions of types or truth are equivalent (`QE`) when they ask the same of equivalent
values, at types or expressions that match, in environments that give equivalent values to the
variables that the match pairs. Shapes ignore the values of variables, so equivalent questions
of shapes are at the same types. Determination gives equivalent questions the same answers
(`det_of_sim`) where the definition of each question simulates that of an equivalent one
(`Sim`): with answers that are ordered on equivalent questions, one way on those that the
definition consults positively and the other way on those that it consults negatively, the
definitions are ordered alike.

Guarded evaluation asks only of the assumptions of propositions, which the semantics answers
alike for all the propositions of a class (`Chain`). So evaluation with answers ordered on these
classes keeps the order of its results, where the functions of the oracle that aren't questions
respect equivalent values (`RespectsValues`): `eval_fw` and `eval_bw`.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The functions of the oracle that aren't questions give the same answers on equivalent
values. -/
structure RespectsValues (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) (a b a2 b2 : Value),
    respects_value_eq O P fuel a b a2 b2 = true
  set_contains : ∀ (P : Program) (fuel : Int) (xs : List Value) (v : Value) (ys : List Value)
    (w : Value), respects_set_contains O P fuel xs v ys w = true
  subset : ∀ (P : Program) (fuel : Int) (xs ys xs2 ys2 : List Value),
    respects_subset O P fuel xs ys xs2 ys2 = true
  bag_get : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (ys : List BagEntry)
    (w : Value), respects_bag_get O P fuel xs v ys w = true
  map_get : ∀ (P : Program) (fuel : Int) (xs : List MapEntry) (k d : Value) (ys : List MapEntry)
    (l e : Value), respects_map_get O P fuel xs k d ys l e = true

theorem Oracle.Respects.values {O : Oracle} (h : O.Respects) : RespectsValues O :=
  ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get⟩

/-! ## Classes of propositions

Guarded evaluation reads the oracle's answers to the assumptions of propositions, which the
semantics gives alike to all the propositions of a class: those that a chain of equivalences
links (`Chain`). -/

/-- `v` and `w` are of a class: a chain of equivalences links them. -/
def Chain (v w : Value) : Prop := ∃ vs, equiv_chain v vs w = true

theorem link_symm {v w : Value} (h : (equiv_value v w || equiv_value w v) = true) :
    (equiv_value w v || equiv_value v w) = true := by
  simp only [Bool.or_eq_true] at h ⊢; exact h.symm

theorem chain_append : ∀ (xs : List Value) {a m b : Value} {ys : List Value},
    equiv_chain a xs m = true → equiv_chain m ys b = true → equiv_chain a (xs ++ m :: ys) b = true
  | [], a, m, b, ys, h1, h2 => by
    simp only [equiv_chain] at h1
    simp only [List.nil_append, equiv_chain, h1, h2, Bool.and_self]
  | u :: xs, a, m, b, ys, h1, h2 => by
    simp only [equiv_chain, Bool.and_eq_true] at h1
    simp only [List.cons_append, equiv_chain, h1.1, Bool.true_and]
    exact chain_append xs h1.2 h2

theorem Chain.trans {a m b : Value} (h1 : Chain a m) (h2 : Chain m b) : Chain a b := by
  obtain ⟨xs, h1⟩ := h1
  obtain ⟨ys, h2⟩ := h2
  exact ⟨_, chain_append xs h1 h2⟩

theorem Chain.of_link {v w : Value} (h : (equiv_value v w || equiv_value w v) = true) : Chain v w :=
  ⟨[], by simpa [equiv_chain] using h⟩

theorem Chain.of_ev {v w : Value} (h : EV v w) : Chain v w := Chain.of_link (by simp [h])

theorem Chain.refl (v : Value) : Chain v v := Chain.of_ev (eqv_refl v)

theorem chain_symm : ∀ (vs : List Value) {v w : Value}, equiv_chain v vs w = true → Chain w v
  | [], v, w, h => Chain.of_link (link_symm (by simpa [equiv_chain] using h))
  | u :: rest, v, w, h => by
    simp only [equiv_chain, Bool.and_eq_true] at h
    exact (chain_symm rest h.2).trans (Chain.of_link (link_symm h.1))

theorem Chain.symm {v w : Value} (h : Chain v w) : Chain w v := by
  obtain ⟨vs, h⟩ := h
  exact chain_symm vs h

open Classical in
/-- The answers `qa` to the assumptions of the propositions of a class, given to all of it, and
`false` to the other questions. -/
noncomputable def classAns (qa : Question → Bool) : Question → Bool
  | .assumption_holds P env p => decide (∃ env2 q, Chain (.PropV p env) (.PropV q env2) ∧
      qa (.assumption_holds P env2 q) = true)
  | .assumption_fails P env p => decide (∃ env2 q, Chain (.PropV p env) (.PropV q env2) ∧
      qa (.assumption_fails P env2 q) = true)
  | _ => false

/-- The answers to the assumptions only, and `false` to the other questions. -/
def guardAns (qa : Question → Bool) : Question → Bool
  | .assumption_holds P env p => qa (.assumption_holds P env p)
  | .assumption_fails P env p => qa (.assumption_fails P env p)
  | _ => false

theorem agree_guardAns (qa : Question → Bool) : AgreeGuard qa (guardAns qa) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Guarded evaluation that returns with some answers to the assumptions returns alike with
answers that hold of more of them. -/
theorem eval_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P true n env e = .Ok v) : eval_with O qa' P true n env e = .Ok v := by
  rw [eval_with_congr (fun _ => agree_guardAns qa)] at h
  rw [eval_with_congr (fun _ => agree_guardAns qa')]
  refine eval_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem apply_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : apply_with O qa P true n f vs = .Ok v) : apply_with O qa' P true n f vs = .Ok v := by
  rw [apply_with_congr' (fun _ => agree_guardAns qa)] at h
  rw [apply_with_congr' (fun _ => agree_guardAns qa')]
  refine apply_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem call_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {v : Value} (h : call_with O qa P true n f tps tenv vs = .Ok v) :
    call_with O qa' P true n f tps tenv vs = .Ok v := by
  rw [call_with_congr' (fun _ => agree_guardAns qa)] at h
  rw [call_with_congr' (fun _ => agree_guardAns qa')]
  refine call_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem classAns_respects (hV : RespectsValues O) (qa : Question → Bool) :
    (O.withAnswers (classAns qa)).Respects := by
  cases hV
  constructor <;> try (with_unfolding_all assumption)
  · intro P env p env2 q
    simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases he : equiv_value (.PropV p env) (.PropV q env2) = true
    · right
      have hc := Chain.of_ev he
      simp only [Oracle.withAnswers, classAns]
      constructor <;> (congr 1; apply propext; constructor) <;>
        rintro ⟨e0, q0, h0, h1⟩
      · exact ⟨e0, q0, hc.symm.trans h0, h1⟩
      · exact ⟨e0, q0, hc.trans h0, h1⟩
      · exact ⟨e0, q0, hc.symm.trans h0, h1⟩
      · exact ⟨e0, q0, hc.trans h0, h1⟩
    · left; simpa using he
  · intros; simp [respects_has_type, Oracle.withAnswers, classAns]

theorem eval_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (env : Env)
    (e : Expr) : eval (O.withAnswers qa) P g n env e = eval_with O qa P g n env e := by
  rw [← eval_with_answer, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (f : Value)
    (vs : List Value) : apply (O.withAnswers qa) P g n f vs = apply_with O qa P g n f vs := by
  rw [← apply_with_answer', Oracle.answer_withAnswers, apply_with_withAnswers]

theorem call_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (f : Id)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call (O.withAnswers qa) P g n f tps tenv vs = call_with O qa P g n f tps tenv vs := by
  rw [← call_with_answer', Oracle.answer_withAnswers, call_with_withAnswers]

theorem RR.ok_r {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β} {b : β}
    (h : RR R r s) (e : s = .Ok b) : ∃ a, r = .Ok a ∧ R a b := by
  subst e; cases r <;> simp only [RR] at h
  exact ⟨_, rfl, h⟩

/-- Answers to the assumptions that hold, from left to right, where they hold of a proposition
of the class. -/
def GuardFw (qa qa' : Question → Bool) : Prop :=
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env2 q) = true) ∧
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env2 q) = true)

theorem GuardFw.up {qa qa' : Question → Bool} (_ : GuardFw qa qa') :
    (∀ P env p, qa (.assumption_holds P env p) = true →
      classAns qa (.assumption_holds P env p) = true) ∧
    (∀ P env p, qa (.assumption_fails P env p) = true →
      classAns qa (.assumption_fails P env p) = true) :=
  ⟨fun P env p h => by simp only [classAns, decide_eq_true_eq]; exact ⟨env, p, Chain.refl _, h⟩,
    fun P env p h => by simp only [classAns, decide_eq_true_eq]; exact ⟨env, p, Chain.refl _, h⟩⟩

theorem GuardFw.down {qa qa' : Question → Bool} (H : GuardFw qa qa') :
    (∀ P env p, classAns qa (.assumption_holds P env p) = true →
      qa' (.assumption_holds P env p) = true) ∧
    (∀ P env p, classAns qa (.assumption_fails P env p) = true →
      qa' (.assumption_fails P env p) = true) :=
  ⟨fun P env p h => by
    simp only [classAns, decide_eq_true_eq] at h
    obtain ⟨e0, q0, hc, h0⟩ := h
    exact H.1 P e0 q0 env p hc.symm h0,
  fun P env p h => by
    simp only [classAns, decide_eq_true_eq] at h
    obtain ⟨e0, q0, hc, h0⟩ := h
    exact H.2 P e0 q0 env p hc.symm h0⟩

/-- Answers to the assumptions that hold, from right to left, where they hold of a proposition
of the class. -/
def GuardBw (qa qa' : Question → Bool) : Prop :=
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa' (.assumption_holds P env2 q) = true → qa (.assumption_holds P env p) = true) ∧
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa' (.assumption_fails P env2 q) = true → qa (.assumption_fails P env p) = true)

theorem GuardBw.fw {qa qa' : Question → Bool} (H : GuardBw qa qa') : GuardFw qa' qa :=
  ⟨fun P env p env2 q hc h => H.1 P env2 q env p hc.symm h,
    fun P env p env2 q hc h => H.2 P env2 q env p hc.symm h⟩

section
variable {P : Program}

/-- Guarded evaluation of two expressions that match, in environments that give equivalent values
to the variables that the match pairs: where the left one returns with some answers, the right
one returns an equivalent value with answers that hold of more of the classes of assumptions. -/
theorem eval_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (tys : List TypeBinding)
    (h : G rho v1 v2 (pair_expr rho e f)) {v : Value}
    (hv : eval_with O qa P true n (.Env tys v1) e = .Ok v) :
    ∃ w, eval_with O qa' P true n (.Env tys v2) f = .Ok w ∧ EV v w := by
  have h1 := eval_with_guard_mono H.up.1 H.up.2 hv
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa) _ n (Nat.le_refl _)
    e f rho v1 v2 tys h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, eval_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

/-- Where the right one returns, the left one returns an equivalent value. -/
theorem eval_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (tys : List TypeBinding)
    (h : G rho v1 v2 (pair_expr rho e f)) {w : Value}
    (hw : eval_with O qa' P true n (.Env tys v2) f = .Ok w) :
    ∃ v, eval_with O qa P true n (.Env tys v1) e = .Ok v ∧ EV v w := by
  have h1 := eval_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa') _ n (Nat.le_refl _)
    e f rho v1 v2 tys h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, eval_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

/-- Answers that answer the assumptions of a class alike are their class-wide answers on the
assumptions. -/
theorem GuardFw.agree {qa : Question → Bool} (H : GuardFw qa qa) : AgreeGuard qa (classAns qa) :=
  have key : ∀ x y : Bool, (x = true → y = true) → (y = true → x = true) → x = y := by decide
  ⟨fun P env p => key _ _ (H.up.1 P env p) (H.down.1 P env p),
    fun P env p => key _ _ (H.up.2 P env p) (H.down.2 P env p)⟩

/-- Guarded evaluation of two expressions that match, in environments that give equivalent values
to the variables that the match pairs, with answers that answer the assumptions of a class alike,
gives equivalent results. -/
theorem eval_rr_resp (hV : RespectsValues O) {qa : Question → Bool} (H : GuardFw qa qa)
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (tys : List TypeBinding)
    (h : G rho v1 v2 (pair_expr rho e f)) :
    RR EV (eval_with O qa P true n (.Env tys v1) e) (eval_with O qa P true n (.Env tys v2) f) := by
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa) _ n (Nat.le_refl _)
    e f rho v1 v2 tys h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  rwa [eval_with_congr (fun _ => H.agree), eval_with_congr (fun _ => H.agree)]

theorem apply_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) {f g : Value} {vs ws : List Value} (hf : EV f g) (hvs : EVs vs ws) {v : Value}
    (hv : apply_with O qa P true n f vs = .Ok v) :
    ∃ w, apply_with O qa' P true n g ws = .Ok w ∧ EV v w := by
  have h1 := apply_with_guard_mono H.up.1 H.up.2 hv
  have hrr := (eqr_iff _ _).1 (apply_respects (P := P) (gd := true) (classAns_respects hV qa) n hf hvs)
  rw [apply_withAnswers_eq, apply_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, apply_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

theorem apply_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) {f g : Value} {vs ws : List Value} (hf : EV f g) (hvs : EVs vs ws) {w : Value}
    (hw : apply_with O qa' P true n g ws = .Ok w) :
    ∃ v, apply_with O qa P true n f vs = .Ok v ∧ EV v w := by
  have h1 := apply_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := (eqr_iff _ _).1 (apply_respects (P := P) (gd := true) (classAns_respects hV qa') n hf hvs)
  rw [apply_withAnswers_eq, apply_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, apply_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

theorem call_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) {vs ws : List Value}
    (hvs : EVs vs ws) {v : Value} (hv : call_with O qa P true n f tps tenv vs = .Ok v) :
    ∃ w, call_with O qa' P true n f tps tenv ws = .Ok w ∧ EV v w := by
  have h1 := call_with_guard_mono H.up.1 H.up.2 hv
  have hrr := (eqr_iff _ _).1
    (call_respects (P := P) (gd := true) (classAns_respects hV qa) n f tps tenv hvs)
  rw [call_withAnswers_eq, call_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, call_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

theorem call_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) {vs ws : List Value}
    (hvs : EVs vs ws) {w : Value} (hw : call_with O qa' P true n f tps tenv ws = .Ok w) :
    ∃ v, call_with O qa P true n f tps tenv vs = .Ok v ∧ EV v w := by
  have h1 := call_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := (eqr_iff _ _).1
    (call_respects (P := P) (gd := true) (classAns_respects hV qa') n f tps tenv hvs)
  rw [call_withAnswers_eq, call_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, call_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

end

/-! ## Equivalent questions -/

/-- The types match, where the environments give equivalent values to the variables that the
match pairs. -/
def GT (v1 v2 : List Binding) (t u : Ty) : Prop := ∃ rho, G rho v1 v2 (pair_type rho t u)
def GTs (v1 v2 : List Binding) (ts us : List Ty) : Prop :=
  ∃ rho, G rho v1 v2 (pair_types rho ts us)
def GPs (v1 v2 : List Binding) (ps qs : List Param) : Prop :=
  ∃ rho, G rho v1 v2 (pair_params rho ps qs)
/-- The parameters match, and so do the types under them. -/
def GPT (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2 (join_pairs (pair_params rho ps qs) (pair_type (bind_pairs ps qs rho) t u))
/-- The parameters match, and so do the types under them, each parameter bound for the next
ones. -/
def GST (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2
    (join_pairs (pair_params rho ps qs) (pair_type (bind_pairs_seq ps qs rho) t u))
def GE (v1 v2 : List Binding) (e f : Expr) : Prop := ∃ rho, G rho v1 v2 (pair_expr rho e f)

/-- Equivalent questions. -/
def QE : Question → Question → Prop
  | .has_type P (.Env tys v1) v t, .has_type P' (.Env tys' v2) w u =>
    P = P' ∧ tys = tys' ∧ EV v w ∧ GT v1 v2 t u
  | .holds P (.Env tys v1) e, .holds P' (.Env tys' v2) f => P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .invariant_holds P f args tenv v, .invariant_holds P' f' args' tenv' w =>
    P = P' ∧ f = f' ∧ args = args' ∧ tenv = tenv' ∧ EV v w
  | .function_has_type P (.Env tys v1) f from_ to, .function_has_type P' (.Env tys' v2) g from' to' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GTs v1 v2 from_ from' ∧ GT v1 v2 to to'
  | .pi_has_type P (.Env tys v1) f ps to, .pi_has_type P' (.Env tys' v2) g qs to' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GPT v1 v2 ps qs to to'
  | .function_terminates P (.Env tys v1) f from_, .function_terminates P' (.Env tys' v2) g from' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GTs v1 v2 from_ from'
  | .pi_terminates P (.Env tys v1) f ps, .pi_terminates P' (.Env tys' v2) g qs =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GPs v1 v2 ps qs
  | .sigma_has_type P (.Env tys v1) vs ps to, .sigma_has_type P' (.Env tys' v2) ws qs to' =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GST v1 v2 ps qs to to'
  | .have_types P (.Env tys v1) vs ts, .have_types P' (.Env tys' v2) ws us =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GTs v1 v2 ts us
  | .params_have_types P (.Env tys v1) vs ps, .params_have_types P' (.Env tys' v2) ws qs =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GPs v1 v2 ps qs
  | .all_have_type P (.Env tys v1) vs t, .all_have_type P' (.Env tys' v2) ws u =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GT v1 v2 t u
  | .bag_has_type P (.Env tys v1) xs t, .bag_has_type P' (.Env tys' v2) ys u =>
    P = P' ∧ tys = tys' ∧ EB xs ys ∧ GT v1 v2 t u
  | .map_has_type P (.Env tys v1) xs t u, .map_has_type P' (.Env tys' v2) ys t' u' =>
    P = P' ∧ tys = tys' ∧ EM xs ys ∧ GT v1 v2 t t' ∧ GT v1 v2 u u'
  | .prop_holds P (.Env tys v1) e, .prop_holds P' (.Env tys' v2) f =>
    P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .prop_fails P (.Env tys v1) e, .prop_fails P' (.Env tys' v2) f =>
    P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .fails P (.Env tys v1) e, .fails P' (.Env tys' v2) f => P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .ext_equal P a b, .ext_equal P' a' b' => P = P' ∧ EV a a' ∧ EV b b'
  | .assumption_holds P env p, .assumption_holds P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | .assumption_fails P env p, .assumption_fails P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | .has_shape P (.Env tys _) v t, .has_shape P' (.Env tys' _) w u =>
    P = P' ∧ tys = tys' ∧ EV v w ∧ t = u
  | .function_has_shape P (.Env tys _) f ts t, .function_has_shape P' (.Env tys' _) g us u =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ ts = us ∧ t = u
  | .have_shapes P (.Env tys _) vs ts, .have_shapes P' (.Env tys' _) ws us =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ ts = us
  | .all_have_shape P (.Env tys _) vs t, .all_have_shape P' (.Env tys' _) ws u =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ t = u
  | .bag_has_shape P (.Env tys _) xs t, .bag_has_shape P' (.Env tys' _) ys u =>
    P = P' ∧ tys = tys' ∧ EB xs ys ∧ t = u
  | .map_has_shape P (.Env tys _) xs t u, .map_has_shape P' (.Env tys' _) ys t' u' =>
    P = P' ∧ tys = tys' ∧ EM xs ys ∧ t = t' ∧ u = u'
  | _, _ => False

/-! ## Simulation -/

/-- An order on answers, in one direction or the other. -/
def Imp (d : Bool) (a b : Bool) : Prop :=
  if d then (a = true → b = true) else (b = true → a = true)

/-- The definition of `q` simulates that of `q'`: with answers ordered on equivalent questions,
in the direction `d` on those of polarity `pol` and in the other on the others, the definitions
are ordered in the direction `d`. -/
def Sim (O : Oracle) (pol : Question → Bool) (q q' : Question) : Prop :=
  ∀ (d : Bool) (qa qa' : Question → Bool),
    (∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa q) (O.rhsWith qa' q')

open Classical in
/-- The answers of `E`, and those of `g` to the questions that `E` doesn't answer. -/
noncomputable def fillE (E : Question → Bool → Prop) (g : Question → Bool) (r : Question) :
    Bool :=
  if E r true then true else if E r false then false else g r

theorem fillE_agrees {E : Question → Bool → Prop} (hf : Functional E) (g : Question → Bool) :
    ∀ r γ, E r γ → fillE E g r = γ := by
  intro r γ h
  unfold fillE
  cases γ
  · have hn : ¬ E r true := fun h' => Bool.noConfusion (hf _ _ _ h h')
    simp [hn, h]
  · simp [h]

theorem fillE_true {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = false) (h : fillE E g r = true) : E r true := by
  unfold fillE at h
  by_cases h1 : E r true
  · exact h1
  · by_cases h2 : E r false <;> simp [h1, h2, hg] at h

theorem fillE_of_not {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = true) (h : ¬ E r false) : fillE E g r = true := by
  unfold fillE
  by_cases h1 : E r true <;> simp [h1, h, hg]

variable {O : Oracle}

/-- Determination gives equivalent questions the same answers, where the definition of each
question simulates that of an equivalent one. -/
theorem det_of_sim (hsim : ∀ q q', QE q q' → ∃ pol, Sim O pol q q') {q : Question} {β : Bool}
    (h : O.Det q β) : ∀ q', QE q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', QE q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, ih, hf, hs⟩ q' hq
  obtain ⟨pol, sim⟩ := hsim q q' hq
  refine Oracle.Det.step fun qa' hqa' => ?_
  have no_false : ∀ r r', QE r r' → qa' r' = true → ¬ E r false := fun r r' hr h1 h2 => by
    rw [hqa' _ _ (ih r false h2 r' hr)] at h1; cases h1
  cases β
  · have H := sim false (fillE E pol) qa' fun r r' hr => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (false == true) = false from rfl]
      · exact fun h1 => hqa' _ _ (ih r true (fillE_true hp h1) r' hr)
      · exact fun h1 => fillE_of_not hp (no_false r r' hr h1)
    simp only [Imp, Bool.false_eq_true, ite_false] at H
    rw [hs _ (fillE_agrees hf _)] at H
    cases h' : O.rhsWith qa' q'
    · rfl
    · cases H h'
  · have H := sim true (fillE E fun r => !pol r) qa' fun r r' hr => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (true == false) = false from rfl]
      · exact fun h1 => fillE_of_not (by simp [hp]) (no_false r r' hr h1)
      · exact fun h1 => hqa' _ _ (ih r true (fillE_true (by simp [hp]) h1) r' hr)
    simp only [Imp, ite_true] at H
    exact H (hs _ (fillE_agrees hf _))

end Stainless.Equivalent
