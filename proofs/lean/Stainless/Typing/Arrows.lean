/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Erasure
import Stainless.Typing.Base
import Stainless.Typing.Tuples
import Stainless.Resolve
import Stainless.Admissible

/-!
# Lambdas and applications under a context

The open rules for a lambda of one parameter and for its application, as the typing judgment
uses them.

The semantics types a closure on the values that aren't determined not to have the erased types
of its parameters, at the erased result type, as well as on those of the parameter types. So the
rule for lambdas is stated where the two agree: the parameter is of a type whose values the
semantics decides and that is its own erasure (`Ground`), and the
values of the result type are values of its erasure, which `Typing/Erasure.lean` proves of the
types of `Erasable`. The result type may refer to the parameter. The rule for applications is
the one for a result type that doesn't.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The open judgment in the environments of which `Φ` holds: what the judgment knows of the
environment where a subexpression is evaluated. -/
def SemTypedIn (O : Oracle) (P : Program) (Φ : Env → Prop) (Γ : List (Id × Ty)) (e : Expr)
    (T : Ty) : Prop :=
  ∀ env, Sat O P Γ env → Φ env → Reduces O P env e T

/-- The primitive types: a value has one by its shape. -/
inductive Prim : Ty → Prop
  | int : Prim .IntegerType
  | bool : Prim .BooleanType
  | unit : Prim .UnitType
  | char : Prim .CharType
  | real : Prim .RealType
  | string : Prim .StringType
  | bv {s w} : Prim (.BVType s w)
  | fp {e s} : Prim (.FPType e s)
  | rounding : Prim .RoundingModeType

/-- The primitive types, and the types of functions of one parameter from such a type to such a
type. The semantics decides their values, and they are their own erasure. -/
inductive Ground : Ty → Prop
  | prim {A} : Prim A → Ground A
  | fn {A B} : Ground A → Ground B → Ground (.FunctionType [A] B)

/-- A value has a primitive type by its shape, whatever the environment. -/
theorem Prim.hasType_env {O : Oracle} {P : Program} {A : Ty} (h : Prim A) {env env' : Env}
    {v : Value} (hv : HasType O P env v A) : HasType O P env' v A := by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

/-- The values of the shape of `T` (`has-shape`: without any refinements or invariants) are values
of `T`. The semantics asks of a closure that its results on the shapes of its parameter types be
of the shape of its result type, so the rules for lambdas take it of the parameter types. -/
def ShapeTyped (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env v, HasShape O P env v T → HasType O P env v T

/-- The values of `T` have its shape: the rules for lambdas take it of the erased result type. -/
def TypedShape (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env v, HasType O P env v T → HasShape O P env v T

theorem Prim.shapeTyped {O : Oracle} {P : Program} {A : Ty} (h : Prim A) :
    ShapeTyped O P A := fun _ _ hv => by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

theorem Prim.typedShape {O : Oracle} {P : Program} {A : Ty} (h : Prim A) :
    TypedShape O P A := fun _ _ hv => by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

section
variable {O : Oracle} {P : Program}

theorem Ground.erase {A : Ty} (h : Ground A) : erase A = A := by
  induction h with
  | fn _ _ ihA ihB => simp [Stainless.Semantics.erase, erase_all, ihA, ihB]
  | prim h => cases h <;> simp [Stainless.Semantics.erase]

theorem Ground.ground {A : Ty} (h : Ground A) : ground A = A := by
  induction h with
  | fn _ _ ihA ihB => simp [Stainless.Semantics.ground, ground_all, ihA, ihB]
  | prim h => cases h <;> simp [Stainless.Semantics.ground]

/-- No variable is free in a ground type. -/
theorem notFree_ground (x : Id) (T : Ty) : NotFree x (ground T) := fun tys ps h => by
  rw [closed_ground T tys tys [], Option.some.injEq] at h
  subst h; simp

theorem Ground.notFree {A : Ty} (h : Ground A) (x : Id) : NotFree x A :=
  h.ground ▸ notFree_ground x A

theorem Ground.resolve (hO : O.Sound) {A : Ty} (h : Ground A) (tenv : List TypeBinding) :
    O.resolve tenv A = A := by
  induction h with
  | fn _ _ ihA ihB => rw [resolve_function hO, resolve_cons hO, resolve_nil hO, ihA, ihB]
  | prim h => cases h <;> rw [hO.resolve]

/-- Ground types resolved and grounded again in a list. -/
theorem ground_resolve_list (hO : O.Sound) (tenv : List TypeBinding) : ∀ (ts : List Ty),
    (∀ t ∈ ts, ground (O.resolve tenv t) = t) → ground_all (O.resolve_all tenv ts) = ts
  | [], _ => by rw [resolve_nil hO]; simp [ground_all]
  | t :: ts, h => by
    rw [resolve_cons hO]
    simp only [ground_all, h t List.mem_cons_self,
      ground_resolve_list hO tenv ts fun u hu => h u (List.mem_cons_of_mem _ hu)]

theorem ground_resolve_k (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ s : Nat, ∀ t : Ty, sizeOf t < s → ground (O.resolve tenv (ground t)) = ground t := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs
    have hall : ∀ ts : List Ty, sizeOf ts < s + 1 →
        ∀ t ∈ ground_all ts, ground (O.resolve tenv t) = t := fun ts hts t ht => by
      obtain ⟨a, ha, rfl⟩ := mem_ground_all ht
      exact ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hpar : ∀ ps : List Param, sizeOf ps < s + 1 →
        ∀ t ∈ ground_params ps, ground (O.resolve tenv t) = t := fun ps hps t ht => by
      obtain ⟨x, a, ha, rfl⟩ := mem_ground_params' ht
      exact ih a (by have := param_size ha; omega)
    cases t <;> (try simp at hs)
    case RefinementType x a p => simp only [Stainless.Semantics.ground]; exact ih a (by omega)
    all_goals simp only [Stainless.Semantics.ground]
    all_goals rw [hO.resolve]
    all_goals dsimp only
    all_goals simp only [Stainless.Semantics.ground]
    case TupleType ts => rw [ground_resolve_list hO tenv _ (hall ts (by omega))]
    case SetType a => rw [ih a (by omega)]
    case BagType a => rw [ih a (by omega)]
    case ArrayType a => rw [ih a (by omega)]
    case MapType a b => rw [ih a (by omega), ih b (by omega)]
    case FunctionType ts a =>
      rw [ground_resolve_list hO tenv _ (hall ts (by omega)), ih a (by omega)]
    case ADTType n ts => rw [ground_resolve_list hO tenv _ (hall ts (by omega))]
    case PiType ps a =>
      rw [ground_resolve_list hO tenv _ (hpar ps (by omega)), ih a (by omega)]
    case SigmaType ps a =>
      refine congrArg _ (ground_resolve_list hO tenv _ fun t ht => ?_)
      rcases mem_append_types' ht with h | h
      · exact hpar ps (by omega) t h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact ih a (by omega)

/-- A ground type resolves to itself, up to grounding. -/
theorem ground_resolve (hO : O.Sound) (tenv : List TypeBinding) (t : Ty) :
    ground (O.resolve tenv (ground t)) = ground t :=
  ground_resolve_k hO tenv _ t (Nat.lt_succ_self _)

/-- The semantics decides whether values have one type whose values it decides. -/
theorem wf_haveTypes_single {A : Ty} {env : Env}
    (hw : ∀ v, O.WF (.has_type P env v A)) : ∀ vs, O.WF (.have_types P env vs [A])
  | [] => by wf_leaf
  | v :: rest => by
    have h2 : O.WF (.have_types P env rest []) := by cases rest <;> wf_leaf
    wf_of [hw v, h2]

/-- The semantics decides whether values have the shape of one type whose shapes it decides. -/
theorem wf_haveShapes_single {A : Ty} {env : Env}
    (hw : ∀ v, O.WF (.has_shape P env v A)) : ∀ vs, O.WF (.have_shapes P env vs [A])
  | [] => by wf_leaf
  | v :: rest => by
    have h2 : O.WF (.have_shapes P env rest []) := by cases rest <;> wf_leaf
    wf_of [hw v, h2]

/-- The semantics decides whether a value has the shape of a type of `Ground`, in a program whose
admissible closures have grounded types: a closure that isn't admissible has no function type. -/
theorem Ground.wf_shape {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {A : Ty}
    (h : Ground A) (env : Env) (v : Value) : O.WF (.has_shape P env v A) := by
  cases h with
  | prim h => cases h <;> wf_leaf
  | @fn A B hA hB =>
    by_cases ha : admissible O P v = true
    · exact (hAd.has_shape env v _ (Ground.fn hA hB).erase ha).wf
    · simp only [Bool.not_eq_true] at ha
      cases v <;> first | wf_leaf | exact Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, ha]

/-- The semantics decides whether a value has a type of `Ground`, in a program whose admissible
closures have grounded types. -/
theorem Ground.wf {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {A : Ty}
    (h : Ground A) (env : Env) (v : Value) : O.WF (.has_type P env v A) := by
  cases h with
  | prim h => cases h <;> wf_leaf
  | @fn A B hA hB =>
    by_cases ha : admissible O P v = true
    · exact (hAd.has_type env v _ (Ground.fn hA hB).erase ha).wf
    · simp only [Bool.not_eq_true] at ha
      cases v <;> first | wf_leaf | exact Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, ha]

/-- The values that aren't determined not to have a type of `Ground` are one value of it. -/
theorem mayHaveTypes_ground {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {vs : List Value}
    (h : MayHaveTypes O P env vs [A]) : ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf hAd env v
    have h2 : O.DetA (.have_types P env (w :: rest) []) false := Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the shape of a type of `Ground` are one value of
it. -/
theorem mayHaveShapes_ground {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {vs : List Value}
    (h : MayHaveShapes O P env vs [A]) : ∃ v, vs = [v] ∧ HasShape O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf_shape hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    have h2 : O.DetA (.have_shapes P env (w :: rest) []) false := Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the type of a parameter of a type of `Ground`
are one value of it. -/
theorem paramsMayHaveTypes_ground {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {x : Id}
    {vs : List Value} (h : ParamsMayHaveTypes O P env vs [.Param x A]) :
    ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf hAd env v
    have h2 : O.DetA (.params_have_types P (env_bind env x v) (w :: rest) []) false :=
      Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

theorem bind_all_single {x : Id} {v : Value} {bs : List Binding}
    (h : bind_all [x] [v] = .Ok bs) : bs = [.Binding x v] := by
  simp only [bind_all, Result.Ok.injEq] at h
  exact h.symm

/-- A function of one parameter of a type of `Ground` is a function of the ground type, when
the result type grounds alike in every type environment. -/
theorem hasType_pi_ground (hO : O.Sound) {env : Env} {f : Value} {y : Id} {A B : Ty}
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hA : Ground A) (hB : ∀ tenv, ground (O.resolve tenv B) = ground B)
    (h : HasType O P env f (.PiType [.Param y A] B)) :
    HasType O P env f (.FunctionType [A] (ground B)) := by
  obtain ⟨params, body, cenv, rfl, hadm, heq, hpart, hterm⟩ := hasType_pi.mp h
  have hgA : ground_params (O.resolve_params (env_types env) [.Param y A]) = [A] := by
    rw [resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp [ground_params, hA.ground]
  have hsingle : ∀ {vs}, ¬ O.DetA (.have_types P env vs [A]) false →
      ∃ v, vs = [v] ∧ HasType O P env v A := fun hd => mayHaveTypes_ground hA hAd hd
  -- whenever the closure returns on a value of `A`, the result is of the erased result type
  have hres : ∀ vs fuel r, apply O.highA P true fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.DetA (.have_types P env vs [A]) false → HasType O P env r (ground B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := hsingle hd
    have := (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).2.1
      (by rw [hgA]; exact hd)
    rwa [hB] at this
  have hresS : ∀ vs fuel r, apply O.highA P true fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.DetA (.have_shapes P env vs [A]) false → HasShape O P env r (ground B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := mayHaveShapes_ground hA hAd hd
    have := (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).1
      (by rw [hgA]; exact hd)
    rwa [hB] at this
  have hfun : O.DetA (.function_has_type P env (.ClosureV params body cenv) [A] (ground B))
      true := by
    refine Oracle.DetA.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases hr : apply_with O qa P true fuel (.ClosureV params body cenv) vs = .Ok r <;>
      simp [hr]
    have hr := hqa.apply_high hr
    rw [resolve_cons hO, resolve_nil hO, hA.resolve hO, ground_resolve hO]
    simp only [ground_all, hA.ground]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hd : O.DetA (.have_shapes P env vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hresS vs fuel r hr hd)]
    · by_cases hd : O.DetA (.have_types P env vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hres vs fuel r hr hd)]
    · by_cases hd : O.DetA (.have_types P env vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hres vs fuel r hr hd)]
  have hterm' : O.DetA (.function_terminates P env (.ClosureV params body cenv) [A]) true := by
    cases P with
    | Program fs cs ss is eq ft =>
      cases ft
      · exact Oracle.DetA.leaf fun _ _ => rfl
      · refine Oracle.DetA.step fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.DetA
            (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs [A]) false
        · exact Or.inl (hqa _ _ hd)
        · obtain ⟨v, rfl, hv⟩ := hsingle hd
          obtain ⟨fuel, r, hr⟩ := hterm rfl [v]
            (paramsHaveTypes_cons.mpr ⟨hv, paramsHaveTypes_nil⟩).may
          exact Or.inr ⟨fuel, r, hqa.apply_low hr⟩
  refine Oracle.DetA.step fun qa hqa => ?_
  simp only [Oracle.rhsWith]
  rw [hqa _ _ hfun, hqa _ _ hterm']
  simp only [Bool.and_true, decide_eq_true_eq]
  rw [heq, resolve_params_cons hO, resolve_params_nil hO, resolve_cons hO, resolve_nil hO,
    hA.resolve hO]
  simp [erase_params, erase_all, hadm]

/-- The types whose values are values of their ground type, as `hasType_ground` proves, and that
ground alike in every type environment (`Erasable.resolve`). -/
inductive Erasable : Ty → Prop
  | same {B} : ground B = B → Erasable B
  | pi {y A B} : Ground A → Erasable B → Erasable (.PiType [.Param y A] B)
  | refine {x u p} : Erasable u → Erasable (.RefinementType x u p)

/-- A type of `Erasable` grounds alike in every type environment. -/
theorem Erasable.resolve (hO : O.Sound) {B : Ty} (hB : Erasable B) (tenv : List TypeBinding) :
    ground (O.resolve tenv B) = ground B := by
  induction hB with
  | @same B0 he =>
    have := ground_resolve hO tenv B0
    rw [he] at this; rw [he]; exact this
  | @pi y A B hA _ ih =>
    rw [hO.resolve]; dsimp only
    rw [resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp only [Stainless.Semantics.ground, ground_params, ih]
  | refine _ ih =>
    rw [hO.resolve]; dsimp only
    simp only [Stainless.Semantics.ground, ih]

/-- A value of a type of `Erasable` is a value of the ground type. -/
theorem hasType_ground (hO : O.Sound) {env : Env} {v : Value} {B : Ty} (hB : Erasable B)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (h : HasType O P env v B) : HasType O P env v (ground B) := by
  induction hB generalizing v with
  | same he => rw [he]; exact h
  | pi hA hB' _ =>
    simp only [Stainless.Semantics.ground, ground_params, hA.ground]
    exact hasType_pi_ground hO (hAd := hAd) hA (hB'.resolve hO) h
  | refine _ ih =>
    simp only [Stainless.Semantics.ground]
    exact ih (hasType_refinement.mp h).1

/-- Pi introduction under a context, for a parameter of a type of `Ground` and a result type of
`Erasable`, whose values are values of its ground type. The result type may refer to the
parameter. -/
theorem semTyped_lam (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {body : Expr} (hA : Ground A) (hE : Erasable B)
    (hsA : ShapeTyped O P A) (hsB : TypedShape O P (ground B))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B) (hadm : LamAdmissible O P [.Param x A] body) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have body_reduces : ∀ v, HasType O P env v A → Reduces O P (env_bind env x v) body B :=
    fun v hv => hb _ ⟨env, v, rfl, hs, hasType_bind hO hV (hA.notFree x) hv⟩ (hΦ env v hφ)
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  have hres : ∀ v r, HasType O P env v A → EvalsH O P (env_bind env x v) body r →
      HasType O P env r (ground B) := fun v r hv hr => by
    obtain ⟨r', hr', ht⟩ := body_reduces v hv
    rw [EvalsH.unique hO hr hr'.toH]
    exact hasType_of_bind hO hV (notFree_ground x B) (hasType_ground hO hE hAd ht)
  have hgA : ground_params (O.resolve_params (env_types env) [.Param x A]) = [A] := by
    rw [resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp [ground_params, hA.ground]
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_) (hadm _)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO,
      hA.resolve hO]
    simp [erase_all, erase_params]
  · rw [hgA] at hvs
    rw [hE.resolve hO]
    obtain ⟨v, rfl, hv⟩ := mayHaveTypes_ground hA hAd hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hres v r hv hr
  · rw [hgA] at hvs
    rw [hE.resolve hO]
    obtain ⟨v, rfl, hv⟩ := mayHaveShapes_ground hA hAd hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hsB env r (hres v r (hsA env v hv) hr)
  · obtain ⟨v, rfl, hv⟩ := paramsMayHaveTypes_ground hA hAd hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv]
    exact body_reduces v hv

/-- Pi introduction under a context, for a parameter of any type, such as a refinement type or
one that refers to the variables of the context. The semantics types a closure on the values
that aren't determined not to have the parameter's type, so the rule asks that these values have
it (the semantics decides the type), and it asks of the results on the values of the erased
parameter type that they be values of the ground result type. -/
theorem semTyped_lamGen (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {body : Expr} (hxA : NotFree x A)
    (hdec : ∀ env, Sat O P Γ env → Φ env → ∀ v,
      ParamsMayHaveTypes O P env [v] [.Param x A] → HasType O P env v A)
    (herased : ∀ env, Sat O P Γ env → Φ env → ∀ v r,
      MayHaveTypes O P env [v] [ground (O.resolve (env_types env) A)] →
      EvalsH O P (env_bind env x v) body r →
      HasType O P env r (ground (O.resolve (env_types env) B)))
    (hshape : ∀ env, Sat O P Γ env → Φ env → ∀ v r,
      MayHaveShapes O P env [v] [ground (O.resolve (env_types env) A)] →
      EvalsH O P (env_bind env x v) body r →
      HasShape O P env r (ground (O.resolve (env_types env) B)))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B) (hadm : LamAdmissible O P [.Param x A] body) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_) (hadm _)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO]
    simp [erase_all, erase_params]
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact herased env hs hφ v r
        (by simpa [resolve_params_cons hO, resolve_params_nil hO, ground_params] using hvs) hr
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact hshape env hs hφ v r
        (by simpa [resolve_params_cons hO, resolve_params_nil hO, ground_params] using hvs) hr
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv]
      exact hb _ ⟨env, v, rfl, hs, hasType_bind hO hV hxA (hdec env hs hφ v hvs)⟩ (hΦ env v hφ)

/-- Pi elimination under a context, for a function of one parameter whose result type doesn't
refer to it. -/
theorem semTyped_app (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {f a : Expr} (hx : NotFree x B)
    (hf : SemTypedIn O P Φ Γ f (.PiType [.Param x A] B)) (ha : SemTypedIn O P Φ Γ a A) :
    SemTypedIn O P Φ Γ (.Application f [a]) B := by
  intro env hs hφ
  obtain ⟨fv, hfv, hpi⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  refine reduces_app_weak hO hV hT (fun y hy => ?_) hfv hpi
    (evalsList_cons hO hav evalsList_nil)
    (paramsHaveTypes_cons.mpr ⟨hA, paramsHaveTypes_nil⟩)
  simp only [param_ids, List.mem_singleton] at hy
  exact hy ▸ hx

/-- The type `B'` is `B` with the variable `x` read as `z`: the two match, pairing `x` with `z`
and every other free variable with itself. This is SystemFR's substitution of a variable for
the parameter in the result type of an application. -/
def Renames (x z : Id) (B B' : Ty) : Prop :=
  ∀ tys, ∃ ps, pair_type tys tys [] B B' = some ps ∧
    ∀ a b, IdPair.IdPair a b ∈ ps → (a = x ∧ b = z) ∨ (a = b ∧ a ≠ x)

theorem lookup_of_evals_var {tys : List TypeBinding} {vars : List Binding} {z : Id} {v : Value}
    (h : Evals O P (.Env tys vars) (.Variable z) v) : lookup_var vars z = .Ok v := by
  obtain ⟨n, hn⟩ := h
  rw [eval] at hn
  simpa [env_vars] using hn

/-- Pi elimination under a context, SystemFR's rule for dependent function types, for an
argument that is a variable: the result has the result type with the parameter read as the
argument. -/
theorem semTyped_app_var (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {x z : Id} {A B B' : Ty} {f : Expr}
    (hr : Renames x z B B') (hf : SemTypedIn O P Φ Γ f (.PiType [.Param x A] B))
    (ha : SemTypedIn O P Φ Γ (.Variable z) A) :
    SemTypedIn O P Φ Γ (.Application f [.Variable z]) B' := by
  intro env hs hφ
  obtain ⟨fv, hfv, hpi⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  cases env with
  | Env tys vars =>
    refine reduces_app_match hO hV hT hfv hpi (evalsList_cons hO hav evalsList_nil)
      (paramsHaveTypes_cons.mpr ⟨hA, paramsHaveTypes_nil⟩) fun bs hbs => ?_
    simp only [param_ids] at hbs
    rw [bind_all_single hbs]
    obtain ⟨ps, hps, hp⟩ := hr tys
    refine ⟨[], ps, hps, Rel.of_captures ((captures_iff _ _ _).2 fun a b hm => ?_)⟩
    rw [lookup_eq]
    rcases hp a b hm with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
    · rw [lookup_of_evals_var hav]
      simp [append_env, lookup_var, lk, eqv_refl]
    · have : lookup_var (append_env [.Binding x av] vars) a = lookup_var vars a :=
        lookup_cons_ne hne
      rw [this]
      cases hl : lookup_var vars a
      · simp [lk, eqv_refl]
      · simp [lk]
      · exact absurd hl (lookup_not_oof _ _)

/-- A value of a type of functions is a closure that returns, on a value of the parameter type,
a value of the result type. -/
theorem hasType_function_inv (hT : Total P) {env : Env} {f : Value} {A B : Ty}
    (h : HasType O P env f (.FunctionType [A] B)) {v : Value} (hv : HasType O P env v A) :
    ∃ fuel r, apply O.lowA P true fuel f [v] = .Ok r ∧ HasType O P env r B := by
  have hvs : MayHaveTypes O P env [v] [A] :=
    (haveTypes_cons.mpr ⟨hv, haveTypes_nil⟩).may
  have := h.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  simp only [Oracle.rhsWith] at this
  cases f <;> try cases this
  rename_i params body cenv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨-, ⟨-, hF⟩, hterm⟩ := this
  have hF' := (Oracle.fillA_true (g := listTyping) rfl).mp hF
  have hterm' := (Oracle.fillA_true (g := listTyping) rfl).mp hterm
  have h1 := hF'.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  have h2 := hterm'.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  cases P with
  | Program fs cs ss is eq ft =>
    cases hT
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h1 h2
    have h2 := h2 [v]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rcases h2 with h2 | ⟨fuel, r, hr⟩
    · exact absurd (upper_have_types.mpr hvs) (upper_ne h2)
    · have h1 := h1 [v] fuel r
      simp only [hr, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at h1
      rcases h1.2.2 with h3 | h3
      · exact absurd (upper_have_types.mpr hvs) (upper_ne h3)
      · refine ⟨fuel, r, ?_, upper_has_type.mp h3⟩
        rw [apply_lowA]
        rw [show O.fillA listTyping = upper O from rfl,
          apply_with_congr' (fun _ => (agree_upper_low : AgreeGuard (upper O) _))] at hr
        exact hr

/-- The elimination of a type of functions under a context. -/
theorem semTyped_app_fn (hO : O.Sound) (hT : Total P) {Φ : Env → Prop} {Γ : List (Id × Ty)}
    {A B : Ty} {f a : Expr} (hf : SemTypedIn O P Φ Γ f (.FunctionType [A] B))
    (ha : SemTypedIn O P Φ Γ a A) : SemTypedIn O P Φ Γ (.Application f [a]) B := by
  intro env hs hφ
  obtain ⟨fv, ⟨n, hn⟩, hfn⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  obtain ⟨m, hm⟩ := evalsList_cons hO hav evalsList_nil
  obtain ⟨k, r, hk, hr⟩ := hasType_function_inv hT hfn hA
  refine ⟨r, ⟨max (max n m) k, ?_⟩, hr⟩
  rw [eval, eval_mono hO (by omega) hn]
  dsimp only
  rw [eval_list_mono hO (by omega) hm]
  exact apply_mono hO (by omega) hk


end

end Stainless.Typing
