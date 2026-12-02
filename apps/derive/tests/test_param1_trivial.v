From elpi.apps Require Import derive derive.param1_trivial.

From elpi.apps Require Import test_derive_corelib test_param1 test_param1_congr.
Import derive.param1. (* for is_eq *)
Import test_derive_corelib.Coverage.
Import test_param1.Coverage.
Import test_param1_congr.Coverage.

Module Coverage.

Elpi derive.param1.trivial is_empty.
Elpi derive.param1.trivial is_unit.
Elpi derive.param1.trivial is_peano.
Elpi derive.param1.trivial is_option.
Elpi derive.param1.trivial is_pair.
Elpi derive.param1.trivial is_seq.
Elpi derive.param1.trivial is_box_peano.
Fail Elpi derive.param1.trivial is_nest. (* expected *)
Elpi derive.param1.trivial is_rose.
Elpi derive.param1.trivial is_rose_p.
Elpi derive.param1.trivial is_rose_o.
Fail Elpi derive.param1.trivial is_w.
Fail Elpi derive.param1.trivial is_vect.
Fail Elpi derive.param1.trivial is_dyn.
Elpi derive.param1.trivial is_zeta.
Elpi derive.param1.trivial is_beta.
Fail Elpi derive.param1.trivial is_iota.
Elpi derive.param1.trivial is_large.
Elpi derive.param1.trivial is_prim_int.
Elpi derive.param1.trivial is_prim_float.
Elpi derive.param1.trivial is_prim_string.
Elpi derive.param1.trivial is_fo_record.
Elpi derive.param1.trivial is_pa_record.
Elpi derive.param1.trivial is_pr_record.
Fail Elpi derive.param1.trivial is_dep_record.
Elpi derive.param1.trivial is_enum.
(* Elpi derive.param1.trivial is_bool. done in param1_trivial.v *)
(*
Elpi derive.param1.trivial is_eq. (* ad-hoc *)
*)
Elpi derive.param1.trivial is_sigma_bool.
Elpi derive.param1.trivial is_sigma_bool2.
Elpi derive.param1.trivial is_ord.
Elpi derive.param1.trivial is_ord2.
Elpi derive.param1.trivial is_val.
Elpi derive.param1.trivial is_alias.
Elpi derive.param1.trivial is_mempty.
Elpi derive.param1.trivial is_munit.
Elpi derive.param1.trivial is_mpeano.
Elpi derive.param1.trivial is_moption.
Elpi derive.param1.trivial is_mtree.


End Coverage.

Import Coverage.
Export param1_trivial.exports. (* for is_bool, done in param1_trivial.v *)

Redirect "tmp" Check is_empty_trivial : trivial empty is_empty.
Redirect "tmp" Check is_unit_trivial : trivial unit is_unit.
Redirect "tmp" Check is_peano_trivial : trivial peano is_peano.
Redirect "tmp" Check is_option_trivial : forall A P, trivial A P -> trivial (option A) (is_option A P).
Redirect "tmp" Check is_pair_trivial : forall A P, trivial A P -> forall B Q, trivial B Q -> trivial (pair A B) (is_pair A P B Q).
Redirect "tmp" Check is_seq_trivial : forall A P, trivial A P -> trivial (seq A) (is_seq A P).
Redirect "tmp" Check is_rose_trivial : forall A P, trivial A P -> trivial (rose A) (is_rose A P).
Fail Check is_nest_trivial.
Fail Check is_w_trivial : forall A P, trivial A P -> trivial (w A) (is_w A P).
Fail Check is_vect_trivial : forall A P, trivial A P -> forall i pi, trivial (vect A i) (is_vect A P i pi).
Fail Check is_dyn_trivial.
Redirect "tmp" Check is_zeta_trivial : forall A P, trivial A P -> trivial (zeta A) (is_zeta A P).
Redirect "tmp" Check is_beta_trivial : forall A P, trivial A P -> trivial (beta A) (is_beta A P).
Fail Check is_iota_trivial.
Redirect "tmp" Check is_large_trivial : trivial large is_large.
Redirect "tmp" Check is_prim_int_trivial : trivial prim_int is_prim_int.
Redirect "tmp" Check is_prim_float_trivial : trivial prim_float is_prim_float.

Redirect "tmp" Check is_fo_record_trivial : trivial fo_record is_fo_record.
Redirect "tmp" Check is_pa_record_trivial : forall A P, trivial A P -> trivial (pa_record A) (is_pa_record A P).
Redirect "tmp" Check is_pr_record_trivial : forall A P, trivial A P -> trivial (pr_record A) (is_pr_record A P).
Redirect "tmp" Check is_enum_trivial : trivial enum is_enum.
Redirect "tmp" Check is_sigma_bool_trivial : trivial sigma_bool is_sigma_bool.
Redirect "tmp" Check is_ord_trivial : forall p px, trivial (ord p) (is_ord p px).
Redirect "tmp" Check is_ord2_trivial : forall p px, trivial (ord2 p) (is_ord2 p px).
Redirect "tmp" Check is_val_trivial : trivial val is_val.
Redirect "tmp" Check is_alias_trivial : trivial alias is_alias.

Redirect "tmp" Check is_empty_inhab : full empty is_empty.
Redirect "tmp" Check is_unit_inhab : full unit is_unit.
Redirect "tmp" Check is_peano_inhab : full peano is_peano.
Redirect "tmp" Check is_option_inhab : forall A P, full A P -> full (option A) (is_option A P).
Redirect "tmp" Check is_pair_inhab : forall A P, full A P -> forall B Q, full B Q -> full (pair A B) (is_pair A P B Q).
Redirect "tmp" Check is_seq_inhab : forall A P, full A P -> full (seq A) (is_seq A P).
Redirect "tmp" Check is_rose_inhab : forall A P, full A P -> full (rose A) (is_rose A P).
Fail Check is_nest_inhab.
Fail Check is_w_inhab : forall A P, full A P -> full (w A) (is_w A P).
Fail Check is_vect_inhab : forall A P, full A P -> forall i pi, full (vect A i) (is_vect A P i pi).
Fail Check is_dyn_inhab.
Redirect "tmp" Check is_zeta_inhab : forall A P, full A P -> full (zeta A) (is_zeta A P).
Redirect "tmp" Check is_beta_inhab : forall A P, full A P -> full (beta A) (is_beta A P).
Fail Check is_iota_inhab.
Redirect "tmp" Check is_large_inhab : full large is_large.
Redirect "tmp" Check is_prim_int_inhab : full prim_int is_prim_int.
Redirect "tmp" Check is_prim_float_inhab : full prim_float is_prim_float.

Redirect "tmp" Check is_fo_record_inhab : full fo_record is_fo_record.
Redirect "tmp" Check is_pa_record_inhab : forall A P, full A P -> full (pa_record A) (is_pa_record A P).
Redirect "tmp" Check is_pr_record_inhab : forall A P, full A P -> full (pr_record A) (is_pr_record A P).
Redirect "tmp" Check is_enum_inhab : full enum is_enum.

Redirect "tmp" Check is_sigma_bool_inhab : full sigma_bool is_sigma_bool.
Redirect "tmp" Check is_ord_inhab : forall p px, full (ord p) (is_ord p px).
Redirect "tmp" Check is_ord2_inhab : forall p px, full (ord2 p) (is_ord2 p px).
Redirect "tmp" Check is_val_inhab : full val is_val.

Redirect "tmp" Check is_alias_inhab : full alias is_alias.

Redirect "tmp" Check is_mempty_trivial : trivial mempty is_mempty.
Redirect "tmp" Check is_munit_trivial : trivial munit is_munit.
Redirect "tmp" Check is_mpeano_trivial : trivial mpeano is_mpeano.
Redirect "tmp" Check is_moption_trivial :
  forall A P, trivial A P -> trivial (moption A) (is_moption A P).
Redirect "tmp" Check is_moption'_trivial :
  forall A P, trivial A P -> trivial (moption' A) (is_moption' A P).
Redirect "tmp" Check is_mtree_trivial :
  forall A P, trivial A P -> trivial (mtree A) (is_mtree A P).
Redirect "tmp" Check is_mforest_trivial :
  forall A P, trivial A P -> trivial (mforest A) (is_mforest A P).

Redirect "tmp" Check is_mempty_inhab : full mempty is_mempty.
Redirect "tmp" Check is_munit_inhab : full munit is_munit.
Redirect "tmp" Check is_mpeano_inhab : full mpeano is_mpeano.
Redirect "tmp" Check is_moption_inhab :
  forall A P, full A P -> full (moption A) (is_moption A P).
Redirect "tmp" Check is_moption'_inhab :
  forall A P, full A P -> full (moption' A) (is_moption' A P).
Redirect "tmp" Check is_mtree_inhab :
  forall A P, full A P -> full (mtree A) (is_mtree A P).
Redirect "tmp" Check is_mforest_inhab :
  forall A P, full A P -> full (mforest A) (is_mforest A P).

Module InhabStandaloneFirst.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.inhab is_tree.

  Redirect "tmp" Check is_tree_inhab : forall x : tree, is_tree x.
  Redirect "tmp" Check is_forest_inhab : forall x : forest, is_forest x.
End InhabStandaloneFirst.

Module InhabStandaloneSecond.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.inhab is_forest.

  Redirect "tmp" Check is_tree_inhab : forall x : tree, is_tree x.
  Redirect "tmp" Check is_forest_inhab : forall x : forest, is_forest x.
End InhabStandaloneSecond.

Module TrivialStandaloneFirst.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.congr is_tree.
  Elpi derive.param1.trivial is_tree.

  Redirect "tmp" Check is_tree_inhab : forall x : tree, is_tree x.
  Redirect "tmp" Check is_forest_inhab : forall x : forest, is_forest x.
  Redirect "tmp" Check is_tree_trivial : forall x : tree, {u : is_tree x & forall v : is_tree x, u = v}.
  Redirect "tmp" Check is_forest_trivial : forall x : forest, {u : is_forest x & forall v : is_forest x, u = v}.
End TrivialStandaloneFirst.

Module TrivialStandaloneSecond.

  Import test_derive_corelib.Mutual.Tree.

  Elpi derive.param1 tree.
  Elpi derive.param1.congr is_tree.
  Elpi derive.param1.trivial is_forest.

  Redirect "tmp" Check is_tree_inhab : forall x : tree, is_tree x.
  Redirect "tmp" Check is_forest_inhab : forall x : forest, is_forest x.
  Redirect "tmp" Check is_tree_trivial : forall x : tree, {u : is_tree x & forall v : is_tree x, u = v}.
  Redirect "tmp" Check is_forest_trivial : forall x : forest, {u : is_forest x & forall v : is_forest x, u = v}.
End TrivialStandaloneSecond.

Module TrivialParametrizedStandaloneFirst.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  Elpi derive.param1 ptree.
  Elpi derive.param1.congr is_ptree.
  Elpi derive.param1.trivial is_ptree.

  Redirect "tmp" Check is_ptree_inhab :
    forall A P, full A P -> full (ptree A) (is_ptree A P).
  Redirect "tmp" Check is_pforest_inhab :
    forall A P, full A P -> full (pforest A) (is_pforest A P).
  Redirect "tmp" Check is_ptree_trivial :
    forall A P, trivial A P -> trivial (ptree A) (is_ptree A P).
  Redirect "tmp" Check is_pforest_trivial :
    forall A P, trivial A P -> trivial (pforest A) (is_pforest A P).

  Definition unit_trivial : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_ptree_trivial_computes :
    trivial_full _ _ (is_ptree_trivial nat (fun _ => unit) unit_trivial)
      (pnode nat 0 (pempty nat)) =
    is_pnode nat (fun _ => unit) 0 tt (pempty nat)
      (is_pempty nat (fun _ => unit)).
  Proof. vm_compute. reflexivity. Qed.
End TrivialParametrizedStandaloneFirst.

Module TrivialParametrizedStandaloneSecond.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  Elpi derive.param1 ptree.
  Elpi derive.param1.congr is_pforest.
  Elpi derive.param1.trivial is_pforest.

  Redirect "tmp" Check is_ptree_trivial :
    forall A P, trivial A P -> trivial (ptree A) (is_ptree A P).
  Redirect "tmp" Check is_pforest_trivial :
    forall A P, trivial A P -> trivial (pforest A) (is_pforest A P).

  Definition unit_trivial : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_pforest_trivial_uniq_computes :
    trivial_uniq _ _
      (is_pforest_trivial nat (fun _ => unit) unit_trivial)
      (pcons nat (pnode nat 0 (pempty nat)) (pempty nat))
      (is_pcons nat (fun _ => unit)
        (pnode nat 0 (pempty nat))
        (is_pnode nat (fun _ => unit) 0 tt (pempty nat)
          (is_pempty nat (fun _ => unit)))
        (pempty nat) (is_pempty nat (fun _ => unit))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.
End TrivialParametrizedStandaloneSecond.

Module TrivialParametrizedMetaFirst.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive ptree.

  Redirect "tmp" Check is_ptree_trivial :
    forall A P, trivial A P -> trivial (ptree A) (is_ptree A P).
  Redirect "tmp" Check is_pforest_trivial :
    forall A P, trivial A P -> trivial (pforest A) (is_pforest A P).
End TrivialParametrizedMetaFirst.

Module TrivialParametrizedMetaSecond.

  Import test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive pforest.

  Redirect "tmp" Check is_ptree_trivial :
    forall A P, trivial A P -> trivial (ptree A) (is_ptree A P).
  Redirect "tmp" Check is_pforest_trivial :
    forall A P, trivial A P -> trivial (pforest A) (is_pforest A P).
End TrivialParametrizedMetaSecond.

Module TrivialParametrizedTriple.

  Import test_derive_corelib.Mutual.ParametrizedTriple.

  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive palpha.

  Redirect "tmp" Check is_palpha_trivial :
    forall A P, trivial A P -> trivial (palpha A) (is_palpha A P).
  Redirect "tmp" Check is_pbeta_trivial :
    forall A P, trivial A P -> trivial (pbeta A) (is_pbeta A P).
  Redirect "tmp" Check is_pgamma_trivial :
    forall A P, trivial A P -> trivial (pgamma A) (is_pgamma A P).

  Definition unit_trivial : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_palpha_trivial_uniq_cycle_computes :
    trivial_uniq _ _
      (is_palpha_trivial nat (fun _ => unit) unit_trivial)
      (palpha1 nat 0
        (pbeta1 nat (pgamma1 nat (palpha0 nat) (pbeta0 nat))))
      (is_palpha1 nat (fun _ => unit) 0 tt
        (pbeta1 nat (pgamma1 nat (palpha0 nat) (pbeta0 nat)))
        (is_pbeta1 nat (fun _ => unit)
          (pgamma1 nat (palpha0 nat) (pbeta0 nat))
          (is_pgamma1 nat (fun _ => unit)
            (palpha0 nat) (is_palpha0 nat (fun _ => unit))
            (pbeta0 nat) (is_pbeta0 nat (fun _ => unit))))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.
End TrivialParametrizedTriple.

Module TrivialMultipleParameters.

  Inductive duo (A B : Type) : Type :=
  | duo_node (a : A) (b : B) (r : duo_tail)
  with duo_tail (A B : Type) : Type :=
  | duo_end
  | duo_more (r : duo).

  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive duo.

  Redirect "tmp" Check is_duo_trivial :
    forall A PA, trivial A PA ->
    forall B PB, trivial B PB ->
      trivial (duo A B) (is_duo A PA B PB).
  Redirect "tmp" Check is_duo_tail_trivial :
    forall A PA, trivial A PA ->
    forall B PB, trivial B PB ->
      trivial (duo_tail A B) (is_duo_tail A PA B PB).

  Definition unit_trivial_nat : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).
  Definition unit_trivial_bool : trivial bool (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_duo_tail_trivial_uniq_computes :
    trivial_uniq _ _
      (is_duo_tail_trivial nat (fun _ => unit) unit_trivial_nat
        bool (fun _ => unit) unit_trivial_bool)
      (duo_more nat bool (duo_node nat bool 0 true (duo_end nat bool)))
      (is_duo_more nat (fun _ => unit) bool (fun _ => unit)
        (duo_node nat bool 0 true (duo_end nat bool))
        (is_duo_node nat (fun _ => unit) bool (fun _ => unit)
          0 tt true tt (duo_end nat bool)
          (is_duo_end nat (fun _ => unit) bool (fun _ => unit)))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.
End TrivialMultipleParameters.

Module TrivialValueParameter.

  Import test_param1.OtherTests. (* provides is_nat and is_O *)

  Inductive valued (n : nat) : Type :=
  | valued_node (r : valued_tail)
  with valued_tail (n : nat) : Type :=
  | valued_done
  | valued_more (r : valued).

  #[only(param1)] derive valued.
  Elpi derive.param1.congr is_valued.

  Elpi derive.param1.trivial is_valued.

  Redirect "tmp" Check is_valued_trivial :
    forall n Pn, trivial (valued n) (is_valued n Pn).
  Redirect "tmp" Check is_valued_tail_trivial :
    forall n Pn, trivial (valued_tail n) (is_valued_tail n Pn).

  Example is_valued_tail_trivial_uniq_computes :
    trivial_uniq _ _
      (is_valued_tail_trivial 0 is_O)
      (valued_more 0 (valued_node 0 (valued_done 0)))
      (is_valued_more 0 is_O
        (valued_node 0 (valued_done 0))
        (is_valued_node 0 is_O
          (valued_done 0) (is_valued_done 0 is_O))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

End TrivialValueParameter.

Module TrivialHigherKindedParameter.

  (* Keep F phantom: an arbitrary translated higher-kinded relation need not
     have trivial fibers, but its two plain binders must still be preserved. *)
  Inductive hkt (F : Type -> Type) : Type :=
  | hkt_node (r : hkt_tail)
  with hkt_tail (F : Type -> Type) : Type :=
  | hkt_done
  | hkt_more (r : hkt).

  #[only(param1)] derive hkt.
  Elpi derive.param1.congr is_hkt.

  Elpi derive.param1.trivial is_hkt.

  Redirect "tmp" Check is_hkt_trivial :
    forall (F : Type -> Type)
      (PF : forall A : Type, (A -> Type) -> F A -> Type),
      trivial (hkt F) (is_hkt F PF).
  Redirect "tmp" Check is_hkt_tail_trivial :
    forall (F : Type -> Type)
      (PF : forall A : Type, (A -> Type) -> F A -> Type),
      trivial (hkt_tail F) (is_hkt_tail F PF).

  Definition option_reali :
      forall A : Type, (A -> Type) -> option A -> Type :=
    fun A PA x =>
      match x with
      | None _ => unit
      | Some _ a => PA a
      end.

  Example is_hkt_tail_trivial_uniq_computes :
    trivial_uniq _ _
      (is_hkt_tail_trivial option option_reali)
      (hkt_more option (hkt_node option (hkt_done option)))
      (is_hkt_more option option_reali
        (hkt_node option (hkt_done option))
        (is_hkt_node option option_reali
          (hkt_done option)
          (is_hkt_done option option_reali))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

End TrivialHigherKindedParameter.

Module TrivialMixedParameters.

  Import test_param1.OtherTests. (* provides is_nat and is_O *)

  Inductive mixed (A : Type) (n : nat) : Type :=
  | mixed_node (a : A) (r : mixed_tail)
  with mixed_tail (A : Type) (n : nat) : Type :=
  | mixed_done
  | mixed_more (r : mixed).

  #[only(param1)] derive mixed.
  Elpi derive.param1.congr is_mixed.

  Elpi derive.param1.trivial is_mixed.

  Redirect "tmp" Check is_mixed_trivial :
    forall A PA, trivial A PA -> forall n Pn,
      trivial (mixed A n) (is_mixed A PA n Pn).
  Redirect "tmp" Check is_mixed_tail_trivial :
    forall A PA, trivial A PA -> forall n Pn,
      trivial (mixed_tail A n) (is_mixed_tail A PA n Pn).

  Definition unit_trivial : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_mixed_tail_trivial_uniq_computes :
    trivial_uniq _ _
      (is_mixed_tail_trivial nat (fun _ => unit) unit_trivial 0 is_O)
      (mixed_more nat 0 (mixed_node nat 0 1 (mixed_done nat 0)))
      (is_mixed_more nat (fun _ => unit) 0 is_O
        (mixed_node nat 0 1 (mixed_done nat 0))
        (is_mixed_node nat (fun _ => unit) 0 is_O
          1 tt (mixed_done nat 0)
          (is_mixed_done nat (fun _ => unit) 0 is_O))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

End TrivialMixedParameters.

Module TrivialNestedRecursion.

  Inductive nbox (A : Type) : Type := nnone | nsome (x : A).
  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive nbox.

  Inductive nroot (A : Type) : Type :=
  | nroot_node (xs : nbox nbranch)
  with nbranch (A : Type) : Type :=
  | nbranch_node (r : nroot).

  #[only(param1,param1_congr,param1_inhab,param1_trivial)] derive nroot.

  Definition unit_trivial : trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_nroot_trivial_uniq_nested_computes :
    trivial_uniq _ _
      (is_nroot_trivial nat (fun _ => unit) unit_trivial)
      (nroot_node nat (nsome (nbranch nat)
        (nbranch_node nat (nroot_node nat (nnone (nbranch nat))))))
      (is_nroot_node nat (fun _ => unit)
        (nsome (nbranch nat)
          (nbranch_node nat (nroot_node nat (nnone (nbranch nat)))))
        (is_nsome (nbranch nat) (is_nbranch nat (fun _ => unit))
          (nbranch_node nat (nroot_node nat (nnone (nbranch nat))))
          (is_nbranch_node nat (fun _ => unit)
            (nroot_node nat (nnone (nbranch nat)))
            (is_nroot_node nat (fun _ => unit) (nnone (nbranch nat))
              (is_nnone (nbranch nat)
                (is_nbranch nat (fun _ => unit))))))) = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

End TrivialNestedRecursion.
