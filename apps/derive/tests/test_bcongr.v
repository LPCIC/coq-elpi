From elpi.apps Require Import derive derive.bcongr.

From elpi.apps Require Import test_derive_corelib test_projK.

Import test_derive_corelib.Coverage.
Import test_projK.Coverage.

Module Coverage.
Elpi derive.bcongr empty.
Elpi derive.bcongr unit.
Elpi derive.bcongr peano.
Elpi derive.bcongr option.
Elpi derive.bcongr pair.
Elpi derive.bcongr seq.
Elpi derive.bcongr box_peano.
Elpi derive.bcongr rose.
Elpi derive.bcongr rose_p.
Elpi derive.bcongr rose_o.
Elpi derive.bcongr nest.
Elpi derive.bcongr w.
Fail Elpi derive.bcongr vect.
Fail Elpi derive.bcongr dyn.
Elpi derive.bcongr zeta.
Elpi derive.bcongr beta.
Fail Elpi derive.bcongr iota. (* expected *)
(*
Elpi derive.bcongr large.
*)
Elpi derive.bcongr prim_int.
Elpi derive.bcongr prim_float.
Elpi derive.bcongr prim_string.
Elpi derive.bcongr fo_record.
Elpi derive.bcongr pa_record.
Elpi derive.bcongr pr_record.
Fail Elpi derive.bcongr dep_record.
Elpi derive.bcongr enum.
Elpi derive.bcongr eq.
Elpi derive.bcongr bool.
Fail Elpi derive.bcongr sigma_bool.
Fail Elpi derive.bcongr val.
Fail Elpi derive.bcongr ord.
Elpi derive.bcongr mempty.
Elpi derive.bcongr munit.
Elpi derive.bcongr mpeano.
Elpi derive.bcongr moption.
Elpi derive.bcongr mtree.

End Coverage.

Import Coverage.

Redirect "tmp" Check unit_bcongr_tt : reflect (tt = tt) true.

Redirect "tmp" Check peano_bcongr_Zero : reflect (Zero = Zero) true.
Redirect "tmp" Check peano_bcongr_Succ : forall x y b, reflect (x = y) b -> reflect (Succ x = Succ y) b.

Redirect "tmp" Check option_bcongr_None : forall A, reflect (None A = None A) true.
Redirect "tmp" Check option_bcongr_Some : forall A x y b, reflect (x = y) b -> reflect (Some A x = Some A y) b.

Redirect "tmp" Check pair_bcongr_Comma : forall A B x1 x2 b1, reflect (x1 = x2) b1 -> forall y1 y2 b2, reflect (y1 = y2) b2 -> reflect (Comma A B x1 y1 = Comma A B x2 y2) (b1 && b2).

Redirect "tmp" Check seq_bcongr_Nil : forall A, reflect (Nil A = Nil A) true.
Redirect "tmp" Check seq_bcongr_Cons : forall A x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (Cons A x xs = Cons A y ys) (b1 && b2).

Redirect "tmp" Check rose_bcongr_Leaf : forall A x y b, reflect (x = y) b -> reflect (Leaf A x = Leaf A y) b.
Redirect "tmp" Check rose_bcongr_Node : forall A l1 l2 b, reflect (l1 = l2) b -> reflect (Node A l1 = Node A l2) b.

Redirect "tmp" Check nest_bcongr_NilN : forall A, reflect (NilN A = NilN A) true.
Redirect "tmp" Check nest_bcongr_ConsN : forall A x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (ConsN A x xs = ConsN A y ys) (b1 && b2).

Redirect "tmp" Check w_bcongr_via : forall A f g b, reflect (f = g) b -> reflect (via A f = via A g) b.

Fail Check vect_bcongr_VNil.
Fail Check vect_bcongr_VCons.

Fail Check dyn_bcongr_box.

Redirect "tmp" Check zeta_bcongr_Envelope :
  forall A x1 x2 b1, reflect (x1 = x2) b1 ->
    forall y1 y2 b2, reflect (y1 = y2) b2 ->
    reflect (Envelope A x1 y1 = Envelope A x2 y2) (b1 && b2).

Redirect "tmp" Check beta_bcongr_Redex : forall A x y b, reflect (x = y) b -> reflect (Redex A x = Redex A y) b.

Fail Check iota_bcongr_Why.

Redirect "tmp" Check prim_int_bcongr_PI : forall x y b, reflect (x = y) b -> reflect (PI x = PI y) b.
Redirect "tmp" Check prim_float_bcongr_PF : forall x y b, reflect (x = y) b -> reflect (PF x = PF y) b.

(* Check large_bcongr_K1. *)

Redirect "tmp" Check fo_record_bcongr_Build_fo_record :
  forall x1 x2 b1, reflect (x1 = x2) b1 -> 
  forall y1 y2 b2, reflect (y1 = y2) b2 -> 
  reflect (Build_fo_record x1 y1 = Build_fo_record x2 y2) (b1 && b2).
Redirect "tmp" Check pa_record_bcongr_Build_pa_record :
  forall A,
  forall x1 x2 b1, reflect (x1 = x2) b1 -> 
  forall y1 y2 b2, reflect (y1 = y2) b2 -> 
  reflect (Build_pa_record A x1 y1 = Build_pa_record A x2 y2) (b1 && b2).
Redirect "tmp" Check pr_record_bcongr_Build_pr_record :
  forall A,
  forall x1 x2 b1, reflect (x1 = x2) b1 -> 
  forall y1 y2 b2, reflect (y1 = y2) b2 -> 
  reflect (Build_pr_record A x1 y1 = Build_pr_record A x2 y2) (b1 && b2).

Redirect "tmp" Check enum_bcongr_E1 : reflect (E1 = E1) true.
Redirect "tmp" Check enum_bcongr_E2 : reflect (E2 = E2) true.
Redirect "tmp" Check enum_bcongr_E3 : reflect (E3 = E3) true.

Module BcongrStandaloneFirst.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.projK tree.
  Elpi derive.bcongr tree.

  Redirect "tmp" Check tree_bcongr_node : forall x y b, reflect (x = y) b -> reflect (node x = node y) b.
  Redirect "tmp" Check forest_bcongr_empty : reflect (empty = empty) true.
  Redirect "tmp" Check forest_bcongr_cons : forall x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (cons x xs = cons y ys) (b1 && b2).
  Redirect "tmp" Elpi Query derive.bcongr lp:{{
    coq.locate "node" (indc N),
    coq.locate "cons" (indc C),
    bcongr-db N _,
    bcongr-db C _
  }}.
End BcongrStandaloneFirst.

Module BcongrStandaloneSecond.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.projK tree.
  Elpi derive.bcongr forest.

  Redirect "tmp" Check tree_bcongr_node : forall x y b, reflect (x = y) b -> reflect (node x = node y) b.
  Redirect "tmp" Check forest_bcongr_empty : reflect (empty = empty) true.
  Redirect "tmp" Check forest_bcongr_cons : forall x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (cons x xs = cons y ys) (b1 && b2).
End BcongrStandaloneSecond.

Module BcongrMetaFirst.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Tree.

  #[only(projK,bcongr)] derive tree.

  Redirect "tmp" Check tree_bcongr_node : forall x y b, reflect (x = y) b -> reflect (node x = node y) b.
  Redirect "tmp" Check forest_bcongr_empty : reflect (empty = empty) true.
  Redirect "tmp" Check forest_bcongr_cons : forall x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (cons x xs = cons y ys) (b1 && b2).
End BcongrMetaFirst.

Module BcongrMetaSecond.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Tree.

  #[only(projK,bcongr)] derive forest.

  Redirect "tmp" Check tree_bcongr_node : forall x y b, reflect (x = y) b -> reflect (node x = node y) b.
  Redirect "tmp" Check forest_bcongr_empty : reflect (empty = empty) true.
  Redirect "tmp" Check forest_bcongr_cons : forall x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (cons x xs = cons y ys) (b1 && b2).
End BcongrMetaSecond.

Module BcongrPrefixSecond.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Tree.

  #[only(projK,bcongr), prefix="custom_"] derive forest.

  Redirect "tmp" Check tree_bcongr_node : forall x y b, reflect (x = y) b -> reflect (node x = node y) b.
  Redirect "tmp" Check custom_bcongr_empty : reflect (empty = empty) true.
  Redirect "tmp" Check custom_bcongr_cons : forall x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (cons x xs = cons y ys) (b1 && b2).
End BcongrPrefixSecond.


Module BcongrParametrized.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  #[only(projK,bcongr)] derive pforest.

  Redirect "tmp" Check ptree_bcongr_pnode : forall A x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (pnode A x xs = pnode A y ys) (b1 && b2).
  Redirect "tmp" Check pforest_bcongr_pempty : forall A, reflect (pempty A = pempty A) true.
  Redirect "tmp" Check pforest_bcongr_pcons : forall A x y b1, reflect (x = y) b1 -> forall xs ys b2, reflect (xs = ys) b2 -> reflect (pcons A x xs = pcons A y ys) (b1 && b2).
End BcongrParametrized.

Module BcongrIndexed.
  From elpi.apps Require Import derive.bcongr.

  Import test_derive_corelib.Mutual.Indexed.

  (* as for vect, indexes are not supported *)
  Elpi derive.projK iforest.
  Fail Elpi derive.bcongr iforest.
End BcongrIndexed.
