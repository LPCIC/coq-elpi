From elpi.apps Require Import derive derive.induction.

From elpi.apps Require Import test_derive_corelib test_param1 test_param1_functor.

Import test_derive_corelib.Coverage.
Import derive.param1. (* for is_eq *)
Import test_param1.Coverage.
Import test_param1_functor.Coverage.

Module Coverage.
Elpi derive.induction empty.
Elpi derive.induction unit.
Elpi derive.induction peano.
Elpi derive.induction option.
Elpi derive.induction pair.
Elpi derive.induction seq.
Elpi derive.induction box_peano.
Elpi derive.induction rose.
Elpi derive.induction rose_p.
Elpi derive.induction rose_o.
Elpi derive.induction nest.
Elpi derive.induction w.
Elpi derive.induction vect.
Elpi derive.induction dyn.
Elpi derive.induction zeta.
Elpi derive.induction beta.
Elpi derive.induction iota.
Elpi derive.induction large.
Elpi derive.induction prim_int.
Elpi derive.induction prim_float.
Elpi derive.induction prim_string.
Elpi derive.induction fo_record.
Elpi derive.induction pa_record.
Elpi derive.induction pr_record.
Elpi derive.induction dep_record.
Elpi derive.induction enum.
Elpi derive.induction sigma_bool.
Elpi derive.induction bool.
Elpi derive.induction sigma_bool2.
Elpi derive.induction ord.
Elpi derive.induction ord2.
Elpi derive.induction val.
Elpi derive.induction mempty.
Elpi derive.induction munit.
Elpi derive.induction mpeano.
Elpi derive.induction moption.
Elpi derive.induction mtree.
End Coverage.

Import Coverage.
Locate is_unit.

Redirect "tmp" Check empty_induction : forall P : empty -> Prop, forall x, is_empty x -> P x.
Redirect "tmp" Check unit_induction : forall P : unit -> Prop, P tt -> forall x, is_unit x -> P x.
Redirect "tmp" Check peano_induction : forall P, P Zero -> (forall n, P n -> P (Succ n)) -> forall x, is_peano x -> P x.
Redirect "tmp" Check option_induction : forall A PA P, (P (None A)) -> (forall a, PA a -> P (Some A a)) -> forall x, is_option A PA x -> P x.
Redirect "tmp" Check pair_induction : forall A PA B PB P, (forall a, PA a -> forall b, PB b -> P (Comma A B a b)) -> forall x, is_pair A PA B PB x -> P x.
Redirect "tmp" Check seq_induction : forall A PA P, P (Nil A) -> (forall x, PA x -> forall xs, P xs -> P (Cons A x xs)) -> forall l, is_seq A PA l -> P l.
Redirect "tmp" Check rose_induction : forall A PA P, (forall x, PA x -> P (Leaf A x)) -> (forall l, is_seq (rose A) P l -> P (Node A l)) -> forall x, is_rose A PA x -> P x.
Redirect "tmp" Check nest_induction : forall P : forall A : Type, (A -> Type) -> nest A -> Type, (forall A PA, P A PA (NilN A)) -> (forall A PA x, PA x -> forall xs, P (pair A A) (is_pair A PA A PA) xs -> P A PA (ConsN A x xs)) -> forall A PA n, is_nest A PA n -> P A PA n.
Redirect "tmp" Check w_induction : forall A PA P, (forall f, (forall a, PA a -> P (f a)) -> P (via A f)) -> forall x, is_w A PA x -> P x.
Redirect "tmp" Check vect_induction : forall A PA (P : forall n, is_peano n -> vect A n -> Type), P Zero is_Zero (VNil A) -> (forall a, PA a -> forall n, forall nR: is_peano n, forall v : vect A n, P n nR v -> P (Succ n) (is_Succ n nR) (VCons A a n v)) -> forall l lR x, is_vect A PA l lR x -> P l lR x.
Redirect "tmp" Check dyn_induction : forall P, (forall T PT (t : T), PT t -> P (box T t)) -> forall x, is_dyn x -> P x.
Redirect "tmp" Check zeta_induction : forall A PA P, (forall a, PA a -> forall c, PA c -> P (Envelope A a c)) -> forall x, is_zeta A PA x -> P x.
Redirect "tmp" Check iota_induction : forall P, (forall n Pn (a : match n return Type with Zero => peano | Succ _ => unit end), match Pn in is_peano m return match m return Type with Zero => peano | Succ _ => unit end -> Type with is_Zero => is_peano | is_Succ _ _ => is_unit end a -> P (Why n a)) -> forall x, is_iota x -> P x.
Redirect "tmp" Check large_induction : forall P,
  (forall x1, is_unit x1 -> P (K1 x1)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> P (K2 x1 x2)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> P (K3 x1 x2 x3)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> P (K4 x1 x2 x3 x4)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> P (K5 x1 x2 x3 x4 x5)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> P (K6 x1 x2 x3 x4 x5 x6)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> P (K7 x1 x2 x3 x4 x5 x6 x7)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> P (K8 x1 x2 x3 x4 x5 x6 x7 x8)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> P (K9 x1 x2 x3 x4 x5 x6 x7 x8 x9)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> P (K10 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> P (K11 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> P (K12 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> P (K13 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> P (K14 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> P (K15 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> P (K16 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> P (K17 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> P (K18 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> P (K19 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> P (K20 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> P (K21 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> forall x22, is_unit x22 -> P (K22 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> forall x22, is_unit x22 -> forall x23, is_unit x23 -> P (K23 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> forall x22, is_unit x22 -> forall x23, is_unit x23 -> forall x24, is_unit x24 -> P (K24 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> forall x22, is_unit x22 -> forall x23, is_unit x23 -> forall x24, is_unit x24 -> forall x25, is_unit x25 -> P (K25 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25)) ->
  (forall x1, is_unit x1 -> forall x2, is_unit x2 -> forall x3, is_unit x3 -> forall x4, is_unit x4 -> forall x5, is_unit x5 -> forall x6, is_unit x6 -> forall x7, is_unit x7 -> forall x8, is_unit x8 -> forall x9, is_unit x9 -> forall x10, is_unit x10 -> forall x11, is_unit x11 -> forall x12, is_unit x12 -> forall x13, is_unit x13 -> forall x14, is_unit x14 -> forall x15, is_unit x15 -> forall x16, is_unit x16 -> forall x17, is_unit x17 -> forall x18, is_unit x18 -> forall x19, is_unit x19 -> forall x20, is_unit x20 -> forall x21, is_unit x21 -> forall x22, is_unit x22 -> forall x23, is_unit x23 -> forall x24, is_unit x24 -> forall x25, is_unit x25 -> forall x26, is_unit x26 -> P (K26 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)) ->
  forall x, is_large x -> P x.
Redirect "tmp" Check prim_int_induction : forall P, (forall i, is_uint63 i -> P (PI i)) -> forall x, is_prim_int x -> P x.
Redirect "tmp" Check prim_float_induction : forall P, (forall f, is_float64 f -> P (PF f)) -> forall x, is_prim_float x -> P x.
Redirect "tmp" Check fo_record_induction : forall P, (forall x, is_peano x -> forall y, is_unit y -> P (Build_fo_record x y)) -> forall x, is_fo_record x -> P x.
Redirect "tmp" Check pa_record_induction : forall A PA P, (forall x, is_peano x -> forall y, PA y -> P (Build_pa_record A x y)) -> forall x, is_pa_record A PA x -> P x.
Redirect "tmp" Check pr_record_induction : forall A pr P, (forall x, is_peano x -> forall y, pr y -> P (Build_pr_record A x y)) -> forall x, is_pr_record A pr x -> P x.
Redirect "tmp" Check dep_record_induction : forall P, (forall x (px : is_peano x) y, is_vect unit is_unit x px y -> P (Build_dep_record x y)) -> forall x, is_dep_record x -> P x.
Redirect "tmp" Check enum_induction : forall P, (P E1) -> (P E2) -> (P E3) -> forall x, is_enum x -> P x.
Redirect "tmp" Check sigma_bool_induction : forall P, (forall n Pn e, is_eq bool is_bool (is_zero n) (is_is_zero n Pn) true is_true e -> P (Build_sigma_bool n e)) -> forall x, is_sigma_bool x -> P x.
Redirect "tmp" Check sigma_bool2_induction : forall P, (forall n Pn e, is_is_true (is_zero n) (is_is_zero n Pn) e -> P (Build_sigma_bool2 n e)) -> forall x, is_sigma_bool2 x -> P x.
Redirect "tmp" Check ord_induction : forall p Pp P, (forall n Pn l, is_eq bool is_bool (is_leq n p) (is_is_leq n Pn p Pp) true is_true l -> P (mkOrd p n l)) -> forall (o : ord p), is_ord p Pp o -> P o.
Redirect "tmp" Check ord2_induction : forall p Pp P, (forall (o1 : ord p), is_ord p Pp o1 -> forall (o2 : ord p), is_ord p Pp o2 -> P (mkOrd2 p o1 o2)) -> forall (o : ord2 p), is_ord2 p Pp o -> P o.

Module InductionStandaloneFirst.
  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.functor is_tree.
  Elpi derive.induction tree.

  Redirect "tmp" Check tree_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_tree s1 -> P s1.
  Redirect "tmp" Check forest_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_forest s1 -> P0 s1.
End InductionStandaloneFirst.

Module InductionStandaloneSecond.
  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.functor is_tree.
  Elpi derive.induction forest.

  Redirect "tmp" Check tree_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_tree s1 -> P s1.
  Redirect "tmp" Check forest_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_forest s1 -> P0 s1.
End InductionStandaloneSecond.

Module InductionMetaFirst.
  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,induction)] derive tree.

  Redirect "tmp" Check tree_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_tree s1 -> P s1.
  Redirect "tmp" Check forest_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_forest s1 -> P0 s1.
End InductionMetaFirst.

Module InductionMetaSecond.
  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,induction)] derive forest.

  Redirect "tmp" Check tree_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_tree s1 -> P s1.
  Redirect "tmp" Check forest_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_forest s1 -> P0 s1.
End InductionMetaSecond.

Module InductionParametrized.
  Import test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1,param1_functor,induction)] derive pforest.

  Redirect "tmp" Check ptree_induction : forall A PA P P0, (forall x, PA x -> forall f, P0 f -> P (pnode A x f)) -> P0 (pempty A) -> (forall t, P t -> forall f, P0 f -> P0 (pcons A t f)) -> forall s1, is_ptree A PA s1 -> P s1.
  Redirect "tmp" Check pforest_induction : forall A PA P P0, (forall x, PA x -> forall f, P0 f -> P (pnode A x f)) -> P0 (pempty A) -> (forall t, P t -> forall f, P0 f -> P0 (pcons A t f)) -> forall s1, is_pforest A PA s1 -> P0 s1.
End InductionParametrized.

Module InductionIndexed.
  Import test_derive_corelib.Mutual.Indexed.

  Elpi derive.param1 nat.
  #[only(param1,param1_functor,induction)] derive iforest.

  Redirect "tmp" Check itree_induction : forall A PA (P : forall n, is_nat n -> itree A n -> Type) (P0 : forall n, is_nat n -> iforest A n -> Type), (forall a, PA a -> P 0 is_O (ileaf A a)) -> (forall n Pn f, P0 n Pn f -> P (S n) (is_S n Pn) (inode A n f)) -> P0 0 is_O (inil A) -> (forall n Pn t, P n Pn t -> forall f, P0 n Pn f -> P0 (S n) (is_S n Pn) (icons A n t f)) -> forall n Pn s1, is_itree A PA n Pn s1 -> P n Pn s1.
  Redirect "tmp" Check iforest_induction : forall A PA (P : forall n, is_nat n -> itree A n -> Type) (P0 : forall n, is_nat n -> iforest A n -> Type), (forall a, PA a -> P 0 is_O (ileaf A a)) -> (forall n Pn f, P0 n Pn f -> P (S n) (is_S n Pn) (inode A n f)) -> P0 0 is_O (inil A) -> (forall n Pn t, P n Pn t -> forall f, P0 n Pn f -> P0 (S n) (is_S n Pn) (icons A n t f)) -> forall n Pn s1, is_iforest A PA n Pn s1 -> P0 n Pn s1.
End InductionIndexed.

Module InductionNested.
  Inductive ntree : Type := nleaf (n : peano) | nnode (l : seq nforest)
  with nforest : Type := nnil | ncons (t : ntree) (f : nforest).

  #[only(param1,param1_functor,induction)] derive ntree.

  Redirect "tmp" Check ntree_induction : forall P P0, (forall n, is_peano n -> P (nleaf n)) -> (forall l, is_seq nforest P0 l -> P (nnode l)) -> P0 nnil -> (forall t, P t -> forall f, P0 f -> P0 (ncons t f)) -> forall s1, is_ntree s1 -> P s1.
  Redirect "tmp" Check nforest_induction : forall P P0, (forall n, is_peano n -> P (nleaf n)) -> (forall l, is_seq nforest P0 l -> P (nnode l)) -> P0 nnil -> (forall t, P t -> forall f, P0 f -> P0 (ncons t f)) -> forall s1, is_nforest s1 -> P0 s1.
End InductionNested.

Module InductionPrefixSecond.
  Import test_derive_corelib.Mutual.Tree.

  #[only(param1,param1_functor,induction), prefix="custom_"] derive forest.

  Redirect "tmp" Check tree_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_tree s1 -> P s1.
  Redirect "tmp" Check custom_induction : forall P P0, (forall f, P0 f -> P (node f)) -> P0 empty -> (forall t, P t -> forall f, P0 f -> P0 (cons t f)) -> forall s1, is_forest s1 -> P0 s1.
  Fail Check forest_induction.
End InductionPrefixSecond.

Module InductionNonRecursive.
  Import test_derive_corelib.Mutual.NonRecursive.

  #[only(param1,param1_functor,induction)] derive color.

  Redirect "tmp" Check color_induction : forall P P0, P red -> P blue -> P0 circle -> P0 square -> forall s1, is_color s1 -> P s1.
  Redirect "tmp" Check shape_induction : forall P P0, P red -> P blue -> P0 circle -> P0 square -> forall s1, is_shape s1 -> P0 s1.
End InductionNonRecursive.

Module InductionNestedParametrized.
  Inductive ptr (A : Type) : Type := pleaf (a : A) | pnode (l : seq pfo)
  with pfo (A : Type) : Type := pnil | pcons (t : ptr) (f : pfo).

  #[only(param1,param1_functor,induction)] derive ptr.

  Redirect "tmp" Check ptr_induction : forall A PA P P0, (forall a, PA a -> P (pleaf A a)) -> (forall l, is_seq (pfo A) P0 l -> P (pnode A l)) -> P0 (pnil A) -> (forall t, P t -> forall f, P0 f -> P0 (pcons A t f)) -> forall s1, is_ptr A PA s1 -> P s1.
  Redirect "tmp" Check pfo_induction : forall A PA P P0, (forall a, PA a -> P (pleaf A a)) -> (forall l, is_seq (pfo A) P0 l -> P (pnode A l)) -> P0 (pnil A) -> (forall t, P t -> forall f, P0 f -> P0 (pcons A t f)) -> forall s1, is_pfo A PA s1 -> P0 s1.
End InductionNestedParametrized.

(* non uniform parameters are arguments of the motives, as for nest *)
Module InductionNonUniform.
  Unset Uniform Inductive Parameters.
  Inductive na (A : Type) : Type := NA (b : nb (seq A)) | NE
  with nb (A : Type) : Type := NB (a : na A).

  #[only(param1,param1_functor,induction)] derive na.

  Redirect "tmp" Check na_induction : forall (P : forall A, (A -> Type) -> na A -> Type) (P0 : forall A, (A -> Type) -> nb A -> Type), (forall A PA b, P0 (seq A) (is_seq A PA) b -> P A PA (NA A b)) -> (forall A PA, P A PA (NE A)) -> (forall A PA a, P A PA a -> P0 A PA (NB A a)) -> forall A PA s1, is_na A PA s1 -> P A PA s1.
  Redirect "tmp" Check nb_induction : forall (P : forall A, (A -> Type) -> na A -> Type) (P0 : forall A, (A -> Type) -> nb A -> Type), (forall A PA b, P0 (seq A) (is_seq A PA) b -> P A PA (NA A b)) -> (forall A PA, P A PA (NE A)) -> (forall A PA a, P A PA a -> P0 A PA (NB A a)) -> forall A PA s1, is_nb A PA s1 -> P0 A PA s1.
End InductionNonUniform.

Module InductionCoInductive.
  CoInductive sa := SA (n : peano) (b : sb) with sb := SB (a : sa).
  Elpi derive.param1 sa.
  Fail Elpi derive.induction sa.
End InductionCoInductive.

(* the members of a block can live in different sorts *)
Module InductionMixedSorts.
  Inductive mt : Type := MT (p : mp) | MT0
  with mp : Prop := MP (t : mt) | MP0.

  #[only(param1,param1_functor,induction)] derive mt.

  Redirect "tmp" Check mt_induction : forall (P : mt -> Type) (P0 : mp -> Prop), (forall p, P0 p -> P (MT p)) -> P MT0 -> (forall t, P t -> P0 (MP t)) -> P0 MP0 -> forall s1, is_mt s1 -> P s1.
  Redirect "tmp" Check mp_induction : forall (P : mt -> Type) (P0 : mp -> Prop), (forall p, P0 p -> P (MT p)) -> P MT0 -> (forall t, P t -> P0 (MP t)) -> P0 MP0 -> forall s1, is_mp s1 -> P0 s1.
End InductionMixedSorts.
