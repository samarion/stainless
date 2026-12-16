/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Props

/-!
# Simulation: the truth and the failure of propositional terms

The definitions of `prop-holds` and `prop-fails` simulate those of equivalent questions, by the
shape of the term.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The propositional terms, by their shape. -/
def ptag : Expr → Nat
  | .Forall .. => 1
  | .PropAnd _ => 2
  | .PropOr _ => 3
  | .PropImplies .. => 4
  | .PropNot _ => 5
  | .PropEquals .. => 6
  | .PropIf .. => 7
  | .ExtEquals .. => 8
  | .ExtElementOfSet .. => 9
  | .ExtSubsetOf .. => 10
  | _ => 0

theorem pair_ptag {rho : List IdPair} {e f : Expr} {ps : List IdPair}
    (h : pair_expr rho e f = some ps) : ptag e = ptag f := by
  cases e <;> unfold pair_expr at h <;> split at h <;> first | rfl | cases h

section
variable {O : Oracle}

theorem rhs_holds_tag0 {qa : Question → Bool} {P : Program} {env : Env} {f : Expr}
    (h : ptag f = 0) : O.rhsWith qa (.prop_holds P env f) = false := by
  cases f <;> simp [ptag] at h <;> rfl

theorem rhs_fails_tag0 {qa : Question → Bool} {P : Program} {env : Env} {f : Expr}
    (h : ptag f = 0) : O.rhsWith qa (.prop_fails P env f) = false := by
  cases f <;> simp [ptag] at h <;> rfl

variable {d : Bool} {qa qa' : Question → Bool} {pol : Question → Bool} {P : Program}
  {tys : List TypeBinding} {rho : List IdPair} {v1 v2 : List Binding}

theorem all_hold_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (all_hold_with O qa P (.Env tys v1) es) (all_hold_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [all_hold_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_hold_with]
    exact Imp.and (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩) (all_hold_imp H hh es fs h.2)

theorem all_fail_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (all_fail_with O qa P (.Env tys v1) es) (all_fail_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [all_fail_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_fail_with]
    exact Imp.and (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩) (all_fail_imp H hf es fs h.2)

theorem some_holds_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (some_holds_with O qa P (.Env tys v1) es) (some_holds_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [some_holds_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_holds_with]
    exact Imp.or (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩)
      (Imp.and (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩) (some_holds_imp H hh hf es fs h.2))

theorem some_fails_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (some_fails_with O qa P (.Env tys v1) es) (some_fails_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [some_fails_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_fails_with]
    exact Imp.or (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩)
      (Imp.and (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩) (some_fails_imp H hh hf es fs h.2))

/-- The bodies of two quantifiers that match, on the same values of their parameters. -/
theorem body_imp {ps qs : List Param} {b c : Expr} {vs : List Value} {k : Env → Expr → Question}
    (hp : G rho v1 v2 (pair_params rho ps qs))
    (hb : G rho v1 v2 (pair_expr (bind_pairs ps qs rho) b c))
    (hk : ∀ w1 w2, GE w1 w2 b c → Imp d (qa (k (.Env tys w1) b)) (qa' (k (.Env tys w2) c))) :
    Imp d
      (match bind_all (param_ids ps) vs with
        | .Ok bs => qa (k (.Env tys (append_env bs v1)) b)
        | _ => false)
      (match bind_all (param_ids qs) vs with
        | .Ok bs => qa' (k (.Env tys (append_env bs v2)) c)
        | _ => false) := by
  obtain ⟨xs, hxs, -⟩ := hp
  have hl := params_length hxs
  obtain ⟨ys, hys, hrel⟩ := hb
  rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩ <;>
    simp only [hb1, hb2]
  · exact hk _ _ ⟨_, ys, hys, hrel.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)⟩
  · exact (hl2 (by omega)).elim
  · exact (hl1 (by omega)).elim
  · exact Imp.refl _ _

/-! ## Respecting answers

The truth of a quantifier reads the evaluation of its body both ways: that its results hold, and
that it doesn't run out of fuel. So it keeps no order of the answers. With answers that answer
equivalent questions alike, the definitions of equivalent propositions are the same. -/

theorem eq_of_imp {a b : Bool} (h : ∀ d, Imp d a b) : a = b := by
  have h1 := h true; have h2 := h false
  cases a <;> cases b <;> simp_all [Imp]

/-- Trimming the environments to the free variables of two expressions that match keeps their
match. -/
theorem G.trim {rho : List IdPair} {v1 v2 : List Binding} {t u : Expr}
    (h : G rho v1 v2 (pair_expr rho t u)) :
    G [] (sort_bindings (trim_vars t [] v1)) (sort_bindings (trim_vars u [] v2))
      (pair_expr [] t u) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho (pair_expr ([] ++ rho) t u) (pair_expr [] t u) := restr_expr rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  exact ⟨xs0, h0, Rel.of_captures (captures_trim h0 (hrel.captures hcov))⟩

theorem pair_forall (rho : List IdPair) (ps qs : List Param) (b c : Expr) :
    pair_expr rho (.Forall ps b) (.Forall qs c) =
      join_pairs (pair_params rho ps qs) (pair_expr (bind_pairs ps qs rho) b c) := by
  rw (occs := .pos [1]) [pair_expr]

theorem pair_true (rho : List IdPair) :
    pair_expr rho (.BooleanLiteral true) (.BooleanLiteral true) = some [] := by
  unfold pair_expr; simp [pairs_if]

/-- The parameters of two quantifiers that match, in the environments that their domains read. -/
theorem G.forall_params {rho : List IdPair} {v1 v2 : List Binding} {ps qs : List Param}
    {b c : Expr} (h : G rho v1 v2 (pair_expr rho (.Forall ps b) (.Forall qs c))) :
    G [] (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] v1))
      (sort_bindings (trim_vars (.Forall qs (.BooleanLiteral true)) [] v2))
      (pair_params [] ps qs) := by
  have hp := (G.join_iff.1 (pair_forall rho ps qs b c ▸ h)).1
  obtain ⟨xs, -, hr⟩ := id hp
  have ht : G rho v1 v2 (pair_expr rho (.Forall ps (.BooleanLiteral true))
      (.Forall qs (.BooleanLiteral true))) := by
    rw [pair_forall, pair_true]
    exact G.join_iff.2 ⟨hp, ⟨[], rfl, hr.mono fun q hq => by cases hq⟩⟩
  have := G.trim ht
  rw [pair_forall, pair_true] at this
  exact (G.join_iff.1 this).1

theorem ev_set_left {v : Value} {u : Ty} {ys : List Value} (h : EV v (.SetV u ys)) :
    ∃ t xs, v = .SetV t xs ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  cases v
  case SetV t xs =>
    simp only [Inv] at h; obtain ⟨u', ys', h, -, hx⟩ := h; cases h; exact ⟨t, xs, rfl, hx⟩
  case ClosureV ps b env =>
    cases env; simp only [Inv] at h; obtain ⟨_, _, _, _, h, -⟩ := h; cases h
  case PropV t env => cases env; simp only [Inv] at h; obtain ⟨_, _, _, h, -⟩ := h; cases h
  all_goals (simp only [Inv] at h; first
    | (obtain ⟨_, h, -⟩ := h; cases h; done)
    | (obtain ⟨_, _, h, -⟩ := h; cases h; done)
    | (obtain ⟨_, _, _, _, h, -⟩ := h; cases h; done)
    | cases h)

section
variable {qa : Question → Bool} (hqa : ∀ r r', QE r r' → qa r = qa r')
include hqa

theorem ext_member_eq {P : Program} : ∀ {xs ys : List Value} {a b : Value}, EVs xs ys → EV a b →
    ext_member_with O qa P xs a = ext_member_with O qa P ys b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, a, b, h, hab => by
    simp [EVs] at h
    simp only [ext_member_with]
    rw [hqa (.ext_equal P a x) (.ext_equal P b y) ⟨rfl, hab, h.1⟩, ext_member_eq h.2 hab]

theorem ext_subset_eq {P : Program} : ∀ {xs xs' ys ys' : List Value}, EVs xs xs' → EVs ys ys' →
    ext_subset_with O qa P xs ys = ext_subset_with O qa P xs' ys'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | x :: xs, x' :: xs', ys, ys', h, hy => by
    simp [EVs] at h
    simp only [ext_subset_with]
    rw [ext_member_eq hqa hy h.1, ext_subset_eq h.2 hy]

theorem vh_eq {P : Program} {v w : Value} (h : EV v w) :
    value_holds_with O qa P v = value_holds_with O qa P w :=
  eq_of_imp fun _ => vhw_imp (pol := pos) (fun r r' h => Imp.of_eq (hqa r r' h))
    (fun _ _ _ => rfl) h

omit hqa in
theorem rr_oof_iff {r s : Result Value} (h : RR EV r s) : r = .OutOfFuel ↔ s = .OutOfFuel := by
  cases r <;> cases s <;> simp_all [RR]

omit hqa in
open Classical in
/-- The instances of the bodies of two quantifiers, at each fuel and result. -/
theorem forall_ok_iff {E1 E2 : Int → Result Value} (hrr : ∀ n, RR EV (E1 n) (E2 n))
    {f1 f2 : Value → Bool} (hf : ∀ v w, EV v w → f1 v = f2 w) {M1 M2 : Bool} (hM : M1 = M2) :
    (∀ fuel r, (((!decide (E1 fuel = .Ok r)) || f1 r) && M1) = true) ↔
      (∀ fuel r, (((!decide (E2 fuel = .Ok r)) || f2 r) && M2) = true) := by
  subst hM
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h fuel r
    refine ⟨?_, (h fuel r).2⟩
    by_cases he : E2 fuel = .Ok r
    · obtain ⟨a, ha, hav⟩ := (hrr fuel).ok_r he
      exact .inr ((hf a r hav) ▸ ((h fuel a).1.resolve_left (fun hn => hn ha)))
    · exact .inl he
  · intro h fuel r
    refine ⟨?_, (h fuel r).2⟩
    by_cases he : E1 fuel = .Ok r
    · obtain ⟨a, ha, hav⟩ := (hrr fuel).ok he
      exact .inr ((hf r a hav).symm ▸ ((h fuel a).1.resolve_left (fun hn => hn ha)))
    · exact .inl he

end

theorem sim_prop_holds (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_holds P env e) q') {qa : Question → Bool}
    (hqa : ∀ r r', QE r r' → qa r = qa r') (d : Bool) :
    Imp d (O.rhsWith qa (.prop_holds P env e)) (O.rhsWith qa q') := by
  have H : ∀ r r', QE r r' → Imp (d == polH r) (qa r) (qa r') :=
    fun r r' h => Imp.of_eq (hqa r r' h)
  have HG := guard_resp hqa
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, rho0, hg0⟩ := h
  have hg := G.trim hg0
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rename_i qs c
      have hF := G.forall_params hg0
      rw [G.join_iff] at hg
      simp only [Oracle.rhsWith, capture]
      refine Imp.of_eq (decide_eq_decide.2 (forall_congr' fun vs => ?_))
      rw [hqa (.params_have_types P (.Env tys (sort_bindings
          (trim_vars (.Forall ps (.BooleanLiteral true)) [] v1))) vs ps)
        (.params_have_types P (.Env tys (sort_bindings
          (trim_vars (.Forall qs (.BooleanLiteral true)) [] v2))) vs qs)
        ⟨rfl, rfl, values_refl' vs, [], hF⟩]
      cases qa (.params_have_types P (.Env tys (sort_bindings
          (trim_vars (.Forall qs (.BooleanLiteral true)) [] v2))) vs qs)
      · simp
      simp only [Bool.not_true, Bool.false_or]
      obtain ⟨xs, hxs, -⟩ := hg.1
      have hl := params_length hxs
      obtain ⟨ys, hys, hrel⟩ := hg.2
      rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
        rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩ <;>
        simp only [hb1, hb2]
      · have hw : G _ _ _ (pair_expr _ b c) :=
          ⟨ys, hys, hrel.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)⟩
        have hrr := fun n => eval_rr_resp (P := P) hV HG n tys hw
        obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
        cases ft
        · refine forall_ok_iff hrr (fun v w h => vh_eq hqa h) ?_
          refine decide_eq_decide.2 (exists_congr fun n => ?_)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact not_congr (rr_oof_iff (hrr n))
        · exact forall_ok_iff hrr (fun v w h => vh_eq hqa h)
            (hqa (.holds _ _ b) (.holds _ _ c) ⟨rfl, rfl, _, hw⟩)
      · exact (hl2 (by omega)).elim
      · exact (hl1 (by omega)).elim
    · exact (G.not_none hg).elim
  case PropAnd es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact all_hold_imp H (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropOr es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact some_holds_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropImplies l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩)
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩,
          (hqa (.ext_equal P a b) (.ext_equal P a' b') ⟨rfl, haa, hbb⟩) ▸ hh⟩⟩
      · rintro ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩,
          (hqa (.ext_equal P a b) (.ext_equal P a' b') ⟨rfl, haa, hbb⟩).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        obtain ⟨u, ys, rfl, -, hxy⟩ := (eqv_iff _ _).1 hss
        exact ⟨fuel, a', u, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (ext_member_eq hqa hxy haa) ▸ hh⟩⟩
      · rintro ⟨fuel, a', u, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        obtain ⟨t, xs, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a, t, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (ext_member_eq hqa hxy haa).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        obtain ⟨u1, xs', rfl, -, hx⟩ := (eqv_iff _ _).1 h1
        obtain ⟨u2, ys', rfl, -, hy⟩ := (eqv_iff _ _).1 h2
        exact ⟨fuel, u1, xs', u2, ys', band_dec'.mpr ⟨⟨hs1, hs2⟩, (ext_subset_eq hqa hx hy) ▸ hh⟩⟩
      · rintro ⟨fuel, u1, xs', u2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        obtain ⟨b1, xs, rfl, hx⟩ := ev_set_left h1
        obtain ⟨b2, ys, rfl, hy⟩ := ev_set_left h2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
          (ext_subset_eq hqa hx hy).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_holds_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl


theorem sim_prop_fails (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_fails P env e) q') {qa : Question → Bool}
    (hqa : ∀ r r', QE r r' → qa r = qa r') (d : Bool) :
    Imp d (O.rhsWith qa (.prop_fails P env e)) (O.rhsWith qa q') := by
  have H : ∀ r r', QE r r' → Imp (d == polF r) (qa r) (qa r') :=
    fun r r' h => Imp.of_eq (hqa r r' h)
  have HG := guard_resp hqa
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, rho0, hg0⟩ := h
  have hg := G.trim hg0
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rename_i qs c
      have hF := G.forall_params hg0
      rw [G.join_iff] at hg
      simp only [Oracle.rhsWith, capture]
      refine Imp.ex (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
        exact Imp.and (Imp.of_eq (hqa (.params_have_types P (.Env tys (sort_bindings
            (trim_vars (.Forall ps (.BooleanLiteral true)) [] v1))) vs ps)
          (.params_have_types P (.Env tys (sort_bindings
            (trim_vars (.Forall qs (.BooleanLiteral true)) [] v2))) vs qs)
          ⟨rfl, rfl, values_refl' vs, [], hF⟩))
          (body_imp (k := fun env b => .fails P env b) hg.1 hg.2
            fun w1 w2 hw => Hp H rfl ⟨rfl, rfl, hw⟩)
    · exact (G.not_none hg).elim
  case PropAnd es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact some_fails_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropOr es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact all_fail_imp H (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropImplies l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩)
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩,
          (hqa (.ext_equal P a b) (.ext_equal P a' b') ⟨rfl, haa, hbb⟩) ▸ hh⟩⟩
      · rintro ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩,
          (hqa (.ext_equal P a b) (.ext_equal P a' b') ⟨rfl, haa, hbb⟩).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        obtain ⟨u, ys, rfl, -, hxy⟩ := (eqv_iff _ _).1 hss
        exact ⟨fuel, a', u, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (ext_member_eq hqa hxy haa) ▸ hh⟩⟩
      · rintro ⟨fuel, a', u, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        obtain ⟨t, xs, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a, t, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (ext_member_eq hqa hxy haa).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
      · rintro ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok hab.2
        obtain ⟨u1, xs', rfl, -, hx⟩ := (eqv_iff _ _).1 h1
        obtain ⟨u2, ys', rfl, -, hy⟩ := (eqv_iff _ _).1 h2
        exact ⟨fuel, u1, xs', u2, ys', band_dec'.mpr ⟨⟨hs1, hs2⟩, (ext_subset_eq hqa hx hy) ▸ hh⟩⟩
      · rintro ⟨fuel, u1, xs', u2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_resp hV HG fuel tys hg.1).ok_r hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_resp hV HG fuel tys hg.2).ok_r hab.2
        obtain ⟨b1, xs, rfl, hx⟩ := ev_set_left h1
        obtain ⟨b2, ys, rfl, hy⟩ := ev_set_left h2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
          (ext_subset_eq hqa hx hy).symm ▸ hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_fails_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl

end

end Stainless.Equivalent
