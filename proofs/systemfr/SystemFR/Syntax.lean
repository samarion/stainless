/-
Ported from SystemFR's `Syntax.v` (https://github.com/epfl-lara/SystemFR):
free variables, substitution, well-formedness, opening and closing.
`open` is a Lean keyword, so the function is `«open»`.
-/
import SystemFR.Trees
import SystemFR.AssocList

namespace SystemFR

def pfv (t : tree) (tag : fv_tag) : List Nat :=
  match t with
  | .fvar y tag' =>
    if tag = tag'
    then [y]
    else []
  | .lvar _ _ => []
  | .notype_err => []
  | .err T => pfv T tag

  | .uu => []

  | .tsize t => pfv t tag

  | .notype_lambda t' => pfv t' tag
  | .lambda T t' => pfv T tag ++ pfv t' tag
  | .app t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .forall_inst t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .type_abs t => pfv t tag
  | .type_inst t T => pfv t tag ++ pfv T tag

  | .pp t1 t2 => pfv t1 tag ++ pfv t2 tag
  | .pi1 t' => pfv t' tag
  | .pi2 t' => pfv t' tag

  | .because t1 t2 => pfv t1 tag ++ pfv t2 tag
  | .get_refinement_witness t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .ttrue => []
  | .tfalse => []
  | .ite t1 t2 t3 => pfv t1 tag ++ pfv t2 tag ++ pfv t3 tag
  | .boolean_recognizer _ t => pfv t tag

  | .zero => []
  | .succ t' => pfv t' tag
  | .tmatch t' t0 ts => pfv t' tag ++ pfv t0 tag ++ pfv ts tag

  | .unary_primitive _ t => pfv t tag
  | .binary_primitive _ t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .tfix T t' => pfv T tag ++ pfv t' tag
  | .notype_tfix t' => pfv t' tag

  | .notype_tlet t1 t2 => pfv t1 tag ++  pfv t2 tag
  | .tlet t1 A t2 => pfv t1 tag ++ pfv A tag ++  pfv t2 tag
  | .trefl t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .tfold T t' => pfv T tag ++ pfv t' tag
  | .tunfold t' => pfv t' tag
  | .tunfold_in t1 t2 => pfv t1 tag ++ pfv t2 tag
  | .tunfold_pos_in t1 t2 => pfv t1 tag ++ pfv t2 tag

  | .tleft t' => pfv t' tag
  | .tright t' => pfv t' tag
  | .sum_match t' tl tr => pfv t' tag ++ pfv tl tag ++ pfv tr tag

  | .typecheck t T => pfv t tag ++ pfv T tag

  | .T_unit => []
  | .T_bool => []
  | .T_nat => []
  | .T_refine A p => pfv A tag ++ pfv p tag
  | .T_type_refine A B => pfv A tag ++ pfv B tag
  | .T_prod A B => pfv A tag ++ pfv B tag
  | .T_arrow A B => pfv A tag ++ pfv B tag
  | .T_sum A B => pfv A tag ++ pfv B tag
  | .T_intersection A B => pfv A tag ++ pfv B tag
  | .T_union A B => pfv A tag ++ pfv B tag
  | .T_top => []
  | .T_bot => []
  | .T_equiv t1 t2 => pfv t1 tag ++ pfv t2 tag
  | .T_forall A B => pfv A tag ++ pfv B tag
  | .T_exists A B => pfv A tag ++ pfv B tag
  | .T_abs T => pfv T tag
  | .T_rec n T0 Ts => pfv n tag ++ pfv T0 tag ++ pfv Ts tag

def fv (t : tree) := pfv t .term_var
def tfv (t : tree) := pfv t .type_var

abbrev tvar_list := List Nat
abbrev context := List (Nat × tree)

def pfv_context : context → fv_tag → List Nat
  | [], _ => []
  | (x, T) :: Γ', tag => x :: pfv T tag ++ pfv_context Γ' tag

def fv_context (Γ : context) := pfv_context Γ .term_var

theorem fv_context_append (Γ1 Γ2 : context) (tag : fv_tag) :
    pfv_context (Γ1 ++ Γ2) tag = pfv_context Γ1 tag ++ pfv_context Γ2 tag := by
  induction Γ1 with
  | nil => rfl
  | cons p Γ ih => obtain ⟨x, T⟩ := p; simp [pfv_context, ih]

def pfv_range : List (Nat × tree) → fv_tag → List Nat
  | [], _ => []
  | (_, t) :: m', tag => pfv t tag ++ pfv_range m' tag

def fv_range (m : List (Nat × tree)) := pfv_range m .term_var

def pclosed_mapping : List (Nat × tree) → fv_tag → Prop
  | [], _ => True
  | (_, t) :: m', tag => pfv t tag = [] ∧ pclosed_mapping m' tag

def closed_mapping (m : List (Nat × tree)) : Prop := pclosed_mapping m .term_var

def psubstitute (t : tree) (l : List (Nat × tree)) (tag : fv_tag) : tree :=
  match t with
  | .fvar x tag' =>
    match lookup l x with
    | none => t
    | some e => if tag = tag' then e else t

  | .lvar _ _ => t
  | .notype_err => t
  | .err T => .err (psubstitute T l tag)

  | .uu => t

  | .tsize t => .tsize (psubstitute t l tag)

  | .notype_lambda t' => .notype_lambda (psubstitute t' l tag)
  | .lambda T t' => .lambda (psubstitute T l tag) (psubstitute t' l tag)
  | .app t1 t2 => .app (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .forall_inst t1 t2 => .forall_inst (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .type_abs t' => .type_abs (psubstitute t' l tag)
  | .type_inst t' T => .type_inst (psubstitute t' l tag) (psubstitute T l tag)

  | .pp t1 t2 => .pp (psubstitute t1 l tag) (psubstitute t2 l tag)
  | .pi1 t' => .pi1 (psubstitute t' l tag)
  | .pi2 t' => .pi2 (psubstitute t' l tag)

  | .because t1 t2 => .because (psubstitute t1 l tag) (psubstitute t2 l tag)
  | .get_refinement_witness t1 t2 => .get_refinement_witness (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .ttrue => t
  | .tfalse => t
  | .ite t1 t2 t3 => .ite (psubstitute t1 l tag) (psubstitute t2 l tag) (psubstitute t3 l tag)
  | .boolean_recognizer r t => .boolean_recognizer r (psubstitute t l tag)

  | .zero => t
  | .succ t' => .succ (psubstitute t' l tag)
  | .tmatch t' t1 t2 => .tmatch (psubstitute t' l tag) (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .unary_primitive o t => .unary_primitive o (psubstitute t l tag)
  | .binary_primitive o t1 t2 => .binary_primitive o (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .tfix T t' => .tfix (psubstitute T l tag) (psubstitute t' l tag)
  | .notype_tfix t' => .notype_tfix (psubstitute t' l tag)

  | .notype_tlet t1 t2 => .notype_tlet (psubstitute t1 l tag) (psubstitute t2 l tag)
  | .tlet t1 T t2 => .tlet (psubstitute t1 l tag) (psubstitute T l tag) (psubstitute t2 l tag)
  | .trefl t1 t2 => .trefl (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .tfold T t' => .tfold (psubstitute T l tag) (psubstitute t' l tag)
  | .tunfold t' => .tunfold (psubstitute t' l tag)
  | .tunfold_in t1 t2 => .tunfold_in (psubstitute t1 l tag) (psubstitute t2 l tag)
  | .tunfold_pos_in t1 t2 => .tunfold_pos_in (psubstitute t1 l tag) (psubstitute t2 l tag)

  | .tleft t' => .tleft (psubstitute t' l tag)
  | .tright t' => .tright (psubstitute t' l tag)
  | .sum_match t' tl tr => .sum_match (psubstitute t' l tag) (psubstitute tl l tag) (psubstitute tr l tag)

  | .typecheck t T => .typecheck (psubstitute t l tag) (psubstitute T l tag)

  | .T_unit => t
  | .T_bool => t
  | .T_nat => t
  | .T_prod T1 T2 => .T_prod (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_arrow T1 T2 => .T_arrow (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_sum T1 T2 => .T_sum (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_refine T p => .T_refine (psubstitute T l tag) (psubstitute p l tag)
  | .T_type_refine T1 T2 => .T_type_refine (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_intersection T1 T2 => .T_intersection (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_union T1 T2 => .T_union (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_top => t
  | .T_bot => t
  | .T_equiv t1 t2 => .T_equiv (psubstitute t1 l tag) (psubstitute t2 l tag)
  | .T_forall T1 T2 => .T_forall (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_exists T1 T2 => .T_exists (psubstitute T1 l tag) (psubstitute T2 l tag)
  | .T_abs T => .T_abs (psubstitute T l tag)
  | .T_rec n T0 Ts => .T_rec (psubstitute n l tag) (psubstitute T0 l tag) (psubstitute Ts l tag)

def substitute (t : tree) (l : List (Nat × tree)) := psubstitute t l .term_var
def substitute_type_vars (t : tree) (l : List (Nat × tree)) := psubstitute t l .type_var

def psubstitute_context : context → List (Nat × tree) → fv_tag → context
  | [], _, _ => []
  | (x, T) :: Γ', l, tag => (x, psubstitute T l tag) :: psubstitute_context Γ' l tag

def substitute_context (Γ : context) (l : List (Nat × tree)) : context :=
  psubstitute_context Γ l .term_var

def wf (t : tree) (k : Nat) : Prop :=
  match t with
  | .fvar _ _ => True
  | .lvar i .term_var => i < k
  | .lvar _ .type_var => True

  | .notype_err => True
  | .err T => wf T k

  | .uu => True

  | .tsize t => wf t k

  | .notype_lambda t' => wf t' (k+1)
  | .lambda T t' => wf T k ∧ wf t' (k+1)
  | .app t1 t2 => wf t1 k ∧ wf t2 k

  | .forall_inst t1 t2 => wf t1 k ∧ wf t2 k

  | .type_abs t => wf t k
  | .type_inst t T => wf t k ∧ wf T k

  | .pp t1 t2 => wf t1 k ∧ wf t2 k
  | .pi1 t => wf t k
  | .pi2 t => wf t k

  | .because t1 t2 => wf t1 k ∧ wf t2 k
  | .get_refinement_witness t1 t2 => wf t1 k ∧ wf t2 (k+1)

  | .ttrue => True
  | .tfalse => True
  | .ite t1 t2 t3 => wf t1 k ∧ wf t2 k ∧ wf t3 k
  | .boolean_recognizer _ t => wf t k

  | .zero => True
  | .succ t' => wf t' k
  | .tmatch t' t1 t2 =>
      wf t' k ∧
      wf t1 k ∧
      wf t2 (k+1)

  | .unary_primitive _ t => wf t k
  | .binary_primitive _ t1 t2 => wf t1 k ∧ wf t2 k

  | .tfix T t' => wf T (k+1) ∧ wf t' (k+2)
  | .notype_tfix t' => wf t' (k+2)

  | .notype_tlet t1 t2 => wf t1 k ∧ wf t2 (k+1)
  | .tlet t1 T t2 => wf t1 k ∧ wf T k ∧ wf t2 (k+1)

  | .trefl t1 t2 => wf t1 k ∧ wf t2 k

  | .tfold T t' => wf T k ∧ wf t' k
  | .tunfold t' => wf t' k
  | .tunfold_in t1 t2 => wf t1 k ∧ wf t2 (k+1)
  | .tunfold_pos_in t1 t2 => wf t1 k ∧ wf t2 (k+1)

  | .tleft t' => wf t' k
  | .tright t' => wf t' k
  | .sum_match t' tl tr => wf t' k ∧ wf tl (k+1) ∧ wf tr (k+1)

  | .typecheck t T => wf t k ∧ wf T k

  | .T_unit => True
  | .T_bool => True
  | .T_nat => True
  | .T_prod T1 T2 => wf T1 k ∧ wf T2 (k+1)
  | .T_arrow T1 T2 => wf T1 k ∧ wf T2 (k+1)
  | .T_sum T1 T2 => wf T1 k ∧ wf T2 k
  | .T_refine T p => wf T k ∧ wf p (k+1)
  | .T_type_refine T1 T2 => wf T1 k ∧ wf T2 (k+1)
  | .T_intersection T1 T2 => wf T1 k ∧ wf T2 k
  | .T_union T1 T2 => wf T1 k ∧ wf T2 k
  | .T_top => True
  | .T_bot => True
  | .T_equiv t1 t2 => wf t1 k ∧ wf t2 k
  | .T_forall T1 T2 => wf T1 k ∧ wf T2 (k+1)
  | .T_exists T1 T2 => wf T1 k ∧ wf T2 (k+1)
  | .T_abs T => wf T k
  | .T_rec n T0 Ts => wf n k ∧ wf T0 k ∧ wf Ts k

def twf (t : tree) (k : Nat) : Prop :=
  match t with
  | .fvar _ _ => True
  | .lvar i .type_var => i < k
  | .lvar _ .term_var => True

  | .err T => twf T k
  | .notype_err => True

  | .uu => True

  | .tsize t => twf t k

  | .notype_lambda t' => twf t' k
  | .lambda T t' => twf T k ∧ twf t' k
  | .app t1 t2 => twf t1 k ∧ twf t2 k

  | .forall_inst t1 t2 => twf t1 k ∧ twf t2 k

  | .type_abs t => twf t (k+1)
  | .type_inst t T => twf t k ∧ twf T k

  | .pp t1 t2 => twf t1 k ∧ twf t2 k
  | .pi1 t => twf t k
  | .pi2 t => twf t k

  | .because t1 t2 => twf t1 k ∧ twf t2 k
  | .get_refinement_witness t1 t2 => twf t1 k ∧ twf t2 k

  | .ttrue => True
  | .tfalse => True
  | .ite t1 t2 t3 => twf t1 k ∧ twf t2 k ∧ twf t3 k
  | .boolean_recognizer _ t => twf t k

  | .zero => True
  | .succ t' => twf t' k
  | .tmatch t' t1 t2 =>
      twf t' k ∧
      twf t1 k ∧
      twf t2 k

  | .unary_primitive _ t => twf t k
  | .binary_primitive _ t1 t2 => twf t1 k ∧ twf t2 k

  | .tfix T t' => twf T k ∧ twf t' k
  | .notype_tfix t' => twf t' k

  | .notype_tlet t1 t2 => twf t1 k ∧ twf t2 k
  | .tlet t1 T t2 => twf t1 k ∧ twf T k ∧ twf t2 k

  | .trefl t1 t2 => twf t1 k ∧ twf t2 k

  | .tfold T t => twf T k ∧ twf t k
  | .tunfold t => twf t k
  | .tunfold_in t1 t2 => twf t1 k ∧ twf t2 k
  | .tunfold_pos_in t1 t2 => twf t1 k ∧ twf t2 k

  | .tleft t => twf t k
  | .tright t => twf t k
  | .sum_match t' tl tr => twf t' k ∧ twf tl k ∧ twf tr k

  | .typecheck t T => twf t k ∧ twf T k

  | .T_unit => True
  | .T_bool => True
  | .T_nat => True
  | .T_prod T1 T2 => twf T1 k ∧ twf T2 k
  | .T_arrow T1 T2 => twf T1 k ∧ twf T2 k
  | .T_sum T1 T2 => twf T1 k ∧ twf T2 k
  | .T_refine T p => twf T k ∧ twf p k
  | .T_type_refine T1 T2 => twf T1 k ∧ twf T2 k
  | .T_intersection T1 T2 => twf T1 k ∧ twf T2 k
  | .T_union T1 T2 => twf T1 k ∧ twf T2 k
  | .T_top => True
  | .T_bot => True
  | .T_equiv t1 t2 => twf t1 k ∧ twf t2 k
  | .T_forall T1 T2 => twf T1 k ∧ twf T2 k
  | .T_exists T1 T2 => twf T1 k ∧ twf T2 k
  | .T_abs T => twf T (k+1)
  | .T_rec n T0 Ts => twf n k ∧ twf T0 k ∧ twf Ts (k+1)

def wfs : List (Nat × tree) → Nat → Prop
  | [], _ => True
  | (_, A) :: Γ', k => wf A k ∧ wfs Γ' k

def twfs : List (Nat × tree) → Nat → Prop
  | [], _ => True
  | (_, A) :: Γ', k => twf A k ∧ twfs Γ' k

def «open» (k : Nat) (t rep : tree) : tree :=
  match t with
  | .fvar _ _ => t
  | .lvar i .term_var => if k = i then rep else t
  | .lvar _ .type_var => t
  | .notype_err => t
  | .err T => .err («open» k T rep)

  | .notype_lambda t' => .notype_lambda («open» (k+1) t' rep)
  | .lambda T t' => .lambda («open» k T rep) («open» (k+1) t' rep)
  | .app t1 t2 => .app («open» k t1 rep) («open» k t2 rep)

  | .forall_inst t1 t2 => .forall_inst («open» k t1 rep) («open» k t2 rep)

  | .type_abs t => .type_abs («open» k t rep)
  | .type_inst t T => .type_inst («open» k t rep) («open» k T rep)

  | .uu => t

  | .tsize t => .tsize («open» k t rep)

  | .pp t1 t2 => .pp («open» k t1 rep) («open» k t2 rep)
  | .pi1 t => .pi1 («open» k t rep)
  | .pi2 t => .pi2 («open» k t rep)

  | .because t1 t2 => .because («open» k t1 rep) («open» k t2 rep)
  | .get_refinement_witness t1 t2 => .get_refinement_witness («open» k t1 rep) («open» (k+1) t2 rep)

  | .ttrue => t
  | .tfalse => t
  | .ite t1 t2 t3 => .ite («open» k t1 rep) («open» k t2 rep) («open» k t3 rep)
  | .boolean_recognizer r t => .boolean_recognizer r («open» k t rep)

  | .zero => t
  | .succ t' => .succ («open» k t' rep)
  | .tmatch t' t1 t2 =>
      .tmatch
          («open» k t' rep)
          («open» k t1 rep)
          («open» (k+1) t2 rep)

  | .unary_primitive o t => .unary_primitive o («open» k t rep)
  | .binary_primitive o t1 t2 => .binary_primitive o («open» k t1 rep) («open» k t2 rep)

  | .tfix T t' => .tfix («open» (k+1) T rep) («open» (k+2) t' rep)
  | .notype_tfix t' => .notype_tfix («open» (k+2) t' rep)

  | .notype_tlet t1 t2 =>
      .notype_tlet («open» k t1 rep) («open» (k+1) t2 rep)
  | .tlet t1 T t2 =>
      .tlet («open» k t1 rep) («open» k T rep) («open» (k+1) t2 rep)
  | .trefl t1 t2 => .trefl («open» k t1 rep) («open» k t2 rep)

  | .tfold T t' => .tfold («open» k T rep) («open» k t' rep)
  | .tunfold t' => .tunfold («open» k t' rep)
  | .tunfold_in t1 t2 => .tunfold_in («open» k t1 rep) («open» (k+1) t2 rep)
  | .tunfold_pos_in t1 t2 => .tunfold_pos_in («open» k t1 rep) («open» (k+1) t2 rep)

  | .tleft t' => .tleft («open» k t' rep)
  | .tright t' => .tright («open» k t' rep)
  | .sum_match t' tl tr => .sum_match («open» k t' rep) («open» (k+1) tl rep) («open» (k+1) tr rep)

  | .typecheck t T => .typecheck («open» k t rep) («open» k T rep)

  | .T_unit => t
  | .T_bool => t
  | .T_nat => t
  | .T_prod T1 T2 => .T_prod («open» k T1 rep) («open» (k+1) T2 rep)
  | .T_arrow T1 T2 => .T_arrow («open» k T1 rep) («open» (k+1) T2 rep)
  | .T_sum T1 T2 => .T_sum («open» k T1 rep) («open» k T2 rep)
  | .T_refine T p => .T_refine («open» k T rep) («open» (k+1) p rep)
  | .T_type_refine T1 T2 => .T_type_refine («open» k T1 rep) («open» (k+1) T2 rep)
  | .T_intersection T1 T2 => .T_intersection («open» k T1 rep) («open» k T2 rep)
  | .T_union T1 T2 => .T_union («open» k T1 rep) («open» k T2 rep)
  | .T_top => t
  | .T_bot => t
  | .T_equiv t1 t2 => .T_equiv («open» k t1 rep) («open» k t2 rep)
  | .T_forall T1 T2 => .T_forall («open» k T1 rep) («open» (k+1) T2 rep)
  | .T_exists T1 T2 => .T_exists («open» k T1 rep) («open» (k+1) T2 rep)
  | .T_abs T => .T_abs («open» k T rep)
  | .T_rec n T0 Ts => .T_rec («open» k n rep) («open» k T0 rep) («open» k Ts rep)

def close (k : Nat) (t : tree) (x : Nat) : tree :=
  match t with
  | .fvar y .term_var => if x = y then .lvar k .term_var else t
  | .fvar _ .type_var => t
  | .lvar _ _ => t
  | .notype_err => t
  | .err T => .err (close k T x)

  | .notype_lambda t' => .notype_lambda (close (k+1) t' x)
  | .lambda T t' => .lambda (close k T x) (close (k+1) t' x)
  | .app t1 t2 => .app (close k t1 x) (close k t2 x)

  | .forall_inst t1 t2 => .forall_inst (close k t1 x) (close k t2 x)

  | .type_abs t => .type_abs (close k t x)
  | .type_inst t T => .type_inst (close k t x) (close k T x)

  | .uu => t

  | .tsize t => .tsize (close k t x)

  | .pp t1 t2 => .pp (close k t1 x) (close k t2 x)
  | .pi1 t => .pi1 (close k t x)
  | .pi2 t => .pi2 (close k t x)

  | .because t1 t2 => .because (close k t1 x) (close k t2 x)
  | .get_refinement_witness t1 t2 => .get_refinement_witness (close k t1 x) (close (k+1) t2 x)

  | .ttrue => t
  | .tfalse => t
  | .ite t1 t2 t3 => .ite (close k t1 x) (close k t2 x) (close k t3 x)
  | .boolean_recognizer r t => .boolean_recognizer r (close k t x)

  | .zero => t
  | .succ t' => .succ (close k t' x)
  | .tmatch t' t1 t2 =>
      .tmatch
          (close k t' x)
          (close k t1 x)
          (close (k+1) t2 x)

  | .unary_primitive o t => .unary_primitive o (close k t x)
  | .binary_primitive o t1 t2 => .binary_primitive o (close k t1 x) (close k t2 x)

  | .tfix T t' => .tfix (close (k+1) T x) (close (k+2) t' x)
  | .notype_tfix t' => .notype_tfix (close (k+2) t' x)

  | .notype_tlet t1 t2 =>
      .notype_tlet (close k t1 x) (close (k+1) t2 x)
  | .tlet t1 T t2 =>
      .tlet (close k t1 x) (close k T x) (close (k+1) t2 x)
  | .trefl t1 t2 => .trefl (close k t1 x) (close k t2 x)

  | .tfold T t' => .tfold (close k T x) (close k t' x)
  | .tunfold t' => .tunfold (close k t' x)
  | .tunfold_in t1 t2 => .tunfold_in (close k t1 x) (close (k+1) t2 x)
  | .tunfold_pos_in t1 t2 => .tunfold_pos_in (close k t1 x) (close (k+1) t2 x)

  | .tleft t' => .tleft (close k t' x)
  | .tright t' => .tright (close k t' x)
  | .sum_match t' tl tr => .sum_match (close k t' x) (close (k+1) tl x) (close (k+1) tr x)

  | .typecheck t T => .typecheck (close k t x) (close k T x)

  | .T_unit => t
  | .T_bool => t
  | .T_nat => t
  | .T_prod T1 T2 => .T_prod (close k T1 x) (close (k+1) T2 x)
  | .T_arrow T1 T2 => .T_arrow (close k T1 x) (close (k+1) T2 x)
  | .T_sum T1 T2 => .T_sum (close k T1 x) (close k T2 x)
  | .T_refine T p => .T_refine (close k T x) (close (k+1) p x)
  | .T_type_refine T1 T2 => .T_type_refine (close k T1 x) (close (k+1) T2 x)
  | .T_intersection T1 T2 => .T_intersection (close k T1 x) (close k T2 x)
  | .T_union T1 T2 => .T_union (close k T1 x) (close k T2 x)
  | .T_top => t
  | .T_bot => t
  | .T_equiv t1 t2 => .T_equiv (close k t1 x) (close k t2 x)
  | .T_forall T1 T2 => .T_forall (close k T1 x) (close (k+1) T2 x)
  | .T_exists T1 T2 => .T_exists (close k T1 x) (close (k+1) T2 x)
  | .T_abs T => .T_abs (close k T x)
  | .T_rec n T0 Ts => .T_rec (close k n x) (close k T0 x) (close k Ts x)

def topen (k : Nat) (t rep : tree) : tree :=
  match t with
  | .fvar _ _ => t
  | .lvar i .type_var => if k = i then rep else t
  | .lvar _ .term_var => t

  | .notype_err => t
  | .err T => .err (topen k T rep)

  | .notype_lambda t' => .notype_lambda (topen k t' rep)
  | .lambda T t' => .lambda (topen k T rep) (topen k t' rep)
  | .app t1 t2 => .app (topen k t1 rep) (topen k t2 rep)

  | .forall_inst t1 t2 => .forall_inst (topen k t1 rep) (topen k t2 rep)

  | .type_abs t => .type_abs (topen (k+1) t rep)
  | .type_inst t T => .type_inst (topen k t rep) (topen k T rep)

  | .uu => t

  | .tsize t => .tsize (topen k t rep)

  | .pp t1 t2 => .pp (topen k t1 rep) (topen k t2 rep)
  | .pi1 t => .pi1 (topen k t rep)
  | .pi2 t => .pi2 (topen k t rep)

  | .because t1 t2 => .because (topen k t1 rep) (topen k t2 rep)
  | .get_refinement_witness t1 t2 => .get_refinement_witness (topen k t1 rep) (topen k t2 rep)

  | .ttrue => t
  | .tfalse => t
  | .ite t1 t2 t3 => .ite (topen k t1 rep) (topen k t2 rep) (topen k t3 rep)
  | .boolean_recognizer r t => .boolean_recognizer r (topen k t rep)

  | .zero => t
  | .succ t' => .succ (topen k t' rep)
  | .tmatch t' t1 t2 =>
      .tmatch
          (topen k t' rep)
          (topen k t1 rep)
          (topen k t2 rep)

  | .unary_primitive o t => .unary_primitive o (topen k t rep)
  | .binary_primitive o t1 t2 => .binary_primitive o (topen k t1 rep) (topen k t2 rep)

  | .tfix T t' => .tfix (topen k T rep) (topen k t' rep)
  | .notype_tfix t' => .notype_tfix (topen k t' rep)

  | .notype_tlet t1 t2 =>
      .notype_tlet (topen k t1 rep) (topen k t2 rep)
  | .tlet t1 T t2 =>
      .tlet (topen k t1 rep) (topen k T rep) (topen k t2 rep)

  | .trefl t1 t2 => .trefl (topen k t1 rep) (topen k t2 rep)

  | .tfold T t => .tfold (topen k T rep) (topen k t rep)
  | .tunfold t => .tunfold (topen k t rep)
  | .tunfold_in t1 t2 => .tunfold_in (topen k t1 rep) (topen k t2 rep)
  | .tunfold_pos_in t1 t2 => .tunfold_pos_in (topen k t1 rep) (topen k t2 rep)

  | .tleft t' => .tleft (topen k t' rep)
  | .tright t' => .tright (topen k t' rep)
  | .sum_match t' tl tr => .sum_match (topen k t' rep) (topen k tl rep) (topen k tr rep)

  | .typecheck t T => .typecheck (topen k t rep) (topen k T rep)

  | .T_unit => t
  | .T_bool => t
  | .T_nat => t
  | .T_prod T1 T2 => .T_prod (topen k T1 rep) (topen k T2 rep)
  | .T_arrow T1 T2 => .T_arrow (topen k T1 rep) (topen k T2 rep)
  | .T_sum T1 T2 => .T_sum (topen k T1 rep) (topen k T2 rep)
  | .T_refine T p => .T_refine (topen k T rep) (topen k p rep)
  | .T_type_refine T1 T2 => .T_type_refine (topen k T1 rep) (topen k T2 rep)
  | .T_intersection T1 T2 => .T_intersection (topen k T1 rep) (topen k T2 rep)
  | .T_union T1 T2 => .T_union (topen k T1 rep) (topen k T2 rep)
  | .T_top => t
  | .T_bot => t
  | .T_equiv t1 t2 => .T_equiv (topen k t1 rep) (topen k t2 rep)
  | .T_forall T1 T2 => .T_forall (topen k T1 rep) (topen k T2 rep)
  | .T_exists T1 T2 => .T_exists (topen k T1 rep) (topen k T2 rep)
  | .T_abs T => .T_abs (topen (k+1) T rep)
  | .T_rec n T0 Ts => .T_rec (topen k n rep) (topen k T0 rep) (topen (k+1) Ts rep)

def tclose (k : Nat) (t : tree) (x : Nat) : tree :=
  match t with
  | .fvar _ .term_var => t
  | .fvar y .type_var => if y = x then .lvar k .type_var else t
  | .lvar _ _ => t

  | .err T => .err (tclose k T x)
  | .notype_err => t

  | .notype_lambda t' => .notype_lambda (tclose k t' x)
  | .lambda T t' => .lambda (tclose k T x) (tclose k t' x)
  | .app t1 t2 => .app (tclose k t1 x) (tclose k t2 x)

  | .forall_inst t1 t2 => .forall_inst (tclose k t1 x) (tclose k t2 x)

  | .type_abs t => .type_abs (tclose (k+1) t x)
  | .type_inst t T => .type_inst (tclose k t x) (tclose k T x)

  | .uu => t

  | .tsize t => .tsize (tclose k t x)

  | .pp t1 t2 => .pp (tclose k t1 x) (tclose k t2 x)
  | .pi1 t => .pi1 (tclose k t x)
  | .pi2 t => .pi2 (tclose k t x)

  | .because t1 t2 => .because (tclose k t1 x) (tclose k t2 x)
  | .get_refinement_witness t1 t2 => .get_refinement_witness (tclose k t1 x) (tclose k t2 x)

  | .ttrue => t
  | .tfalse => t
  | .ite t1 t2 t3 => .ite (tclose k t1 x) (tclose k t2 x) (tclose k t3 x)
  | .boolean_recognizer r t => .boolean_recognizer r (tclose k t x)

  | .zero => t
  | .succ t' => .succ (tclose k t' x)
  | .tmatch t' t1 t2 =>
      .tmatch
          (tclose k t' x)
          (tclose k t1 x)
          (tclose k t2 x)

  | .unary_primitive o t => .unary_primitive o (tclose k t x)
  | .binary_primitive o t1 t2 => .binary_primitive o (tclose k t1 x) (tclose k t2 x)

  | .tfix T t' => .tfix (tclose k T x) (tclose k t' x)
  | .notype_tfix t' => .notype_tfix (tclose k t' x)

  | .notype_tlet t1 t2 =>
      .notype_tlet (tclose k t1 x) (tclose k t2 x)
  | .tlet t1 T t2 =>
      .tlet (tclose k t1 x) (tclose k T x) (tclose k t2 x)
  | .trefl t1 t2 => .trefl (tclose k t1 x) (tclose k t2 x)

  | .tfold T t => .tfold (tclose k T x) (tclose k t x)
  | .tunfold t => .tunfold (tclose k t x)
  | .tunfold_in t1 t2 => .tunfold_in (tclose k t1 x) (tclose k t2 x)
  | .tunfold_pos_in t1 t2 => .tunfold_pos_in (tclose k t1 x) (tclose k t2 x)

  | .tleft t' => .tleft (tclose k t' x)
  | .tright t' => .tright (tclose k t' x)
  | .sum_match t' tl tr => .sum_match (tclose k t' x) (tclose k tl x) (tclose k tr x)

  | .typecheck t T => .typecheck (tclose k t x) (tclose k T x)

  | .T_unit => t
  | .T_bool => t
  | .T_nat => t
  | .T_prod T1 T2 => .T_prod (tclose k T1 x) (tclose k T2 x)
  | .T_arrow T1 T2 => .T_arrow (tclose k T1 x) (tclose k T2 x)
  | .T_sum T1 T2 => .T_sum (tclose k T1 x) (tclose k T2 x)
  | .T_refine T p => .T_refine (tclose k T x) (tclose k p x)
  | .T_type_refine T1 T2 => .T_type_refine (tclose k T1 x) (tclose k T2 x)
  | .T_intersection T1 T2 => .T_intersection (tclose k T1 x) (tclose k T2 x)
  | .T_union T1 T2 => .T_union (tclose k T1 x) (tclose k T2 x)
  | .T_top => t
  | .T_bot => t
  | .T_equiv t1 t2 => .T_equiv (tclose k t1 x) (tclose k t2 x)
  | .T_forall T1 T2 => .T_forall (tclose k T1 x) (tclose k T2 x)
  | .T_exists T1 T2 => .T_exists (tclose k T1 x) (tclose k T2 x)
  | .T_abs T => .T_abs (tclose (k+1) T x)
  | .T_rec n T0 Ts => .T_rec (tclose k n x) (tclose k T0 x) (tclose (k+1) Ts x)

end SystemFR
