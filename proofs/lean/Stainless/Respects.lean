/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types
import Stainless.Respects.Terms
import Stainless.Respects.Functions
import Stainless.Respects.ExtEqual
import Stainless.Respects.Shapes

/-!
# Determination respects equivalence

Two questions are equivalent (`QE`) when they ask the same of equivalent values, at types and
expressions that match, in environments that give equivalent values to the variables that the
match pairs. What the semantics determines of a question, it determines of every equivalent
one: `det_respects`. Nothing is assumed of the oracle's answers on the questions, only that its
answers on values (the equality of values, the members of sets, bags and maps) respect
equivalence: `RespectsValues`.

The definition of each question consults the answers on equivalent questions, some positively
and some negatively, so the proof orders the answers on equivalent questions in a direction and
shows that each definition keeps the order (`Sim`), one lemma per kind of question.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

variable {O : Oracle}

theorem sim_assumption_holds {P : Program} {env : Env} {p : Expr} {q' : Question}
    (h : QE (.assumption_holds P env p) q') (qa : Question → Bool) (d : Bool) :
    Imp d (O.rhsWith qa (.assumption_holds P env p)) (O.rhsWith qa q') := by
  cases q' <;> try exact h.elim
  rename_i P' env' p'
  obtain ⟨rfl, hc⟩ := h
  simp only [Oracle.rhsWith]
  refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.symm.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩

theorem sim_assumption_fails {P : Program} {env : Env} {p : Expr} {q' : Question}
    (h : QE (.assumption_fails P env p) q') (qa : Question → Bool) (d : Bool) :
    Imp d (O.rhsWith qa (.assumption_fails P env p)) (O.rhsWith qa q') := by
  cases q' <;> try exact h.elim
  rename_i P' env' p'
  obtain ⟨rfl, hc⟩ := h
  simp only [Oracle.rhsWith]
  refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.symm.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩

/-- With answers that answer equivalent questions alike, equivalent questions have the same
definitions. -/
theorem rhs_resp (hO : O.Sound) (hV : RespectsValues O) (q q' : Question) (h : QE q q')
    {qa : Question → Bool} (hqa : ∀ r r', QE r r' → qa r = qa r') :
    O.rhsWith qa q = O.rhsWith qa q' := by
  refine eq_of_imp fun d => ?_
  cases q
  case has_type => exact (sim_has_type hO hV h).resp hqa d
  case holds => exact (sim_holds hV h).resp hqa d
  case invariant_holds => exact (sim_invariant hV h).resp hqa d
  case function_has_type => exact sim_function_has_type hV h hqa d
  case pi_has_type => exact sim_pi_has_type hV h hqa d
  case function_terminates => exact sim_function_terminates hV h hqa d
  case pi_terminates => exact sim_pi_terminates hV h hqa d
  case sigma_has_type => exact (sim_sigma h).resp hqa d
  case have_types => exact (sim_have_types h).resp hqa d
  case params_have_types => exact (sim_params h).resp hqa d
  case all_have_type => exact (sim_all_have_type h).resp hqa d
  case bag_has_type => exact (sim_bag h).resp hqa d
  case map_has_type => exact (sim_map h).resp hqa d
  case prop_holds => exact sim_prop_holds hV h hqa d
  case prop_fails => exact sim_prop_fails hV h hqa d
  case fails => exact (sim_fails hV h).resp hqa d
  case ext_equal => exact sim_ext_equal hO hV h hqa d
  case has_shape => exact (sim_has_shape hO hV h).resp hqa d
  case function_has_shape => exact sim_function_has_shape hV h hqa d
  case have_shapes => exact (sim_have_shapes h).resp hqa d
  case all_have_shape => exact (sim_all_have_shape h).resp hqa d
  case bag_has_shape => exact (sim_bag_shape h).resp hqa d
  case map_has_shape => exact (sim_map_shape h).resp hqa d
  case assumption_holds => exact sim_assumption_holds h qa d
  case assumption_fails => exact sim_assumption_fails h qa d

end Stainless.Equivalent
