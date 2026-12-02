(* This is the same derivation set exported by derive.std, kept explicit so
   each standard derivation is tested independently.  Each derive call below
   lives in its own module and is checked against a signature documenting the
   Coq definitions that derivation is expected to add. *)
From Corelib Require Import BinNums Nat ssrbool.
From elpi.apps.derive.tests Require Import test_derive_corelib.
Definition bool_is_true := is_true.
From elpi.apps.derive.elpi Extra Dependency "derive_hook.elpi" as derive_hook_for_mutual_wrapper_test.
From elpi.apps.derive.elpi Extra Dependency "derive.elpi" as derive_core_for_mutual_wrapper_test.
From elpi.apps Require Import
  derive
  derive.map
  derive.lens
  derive.lens_laws
  derive.param1
  derive.param1_congr
  derive.param1_trivial
  derive.param1_functor
  derive.param2
  derive.induction
  derive.tag
  derive.fields
  derive.eqb
  derive.eqbcorrect
  derive.eqbOK
  derive.isK
  derive.projK
  derive.bcongr.

Elpi Command derive_mutual_wrapper_test.
#[synterp] Elpi Accumulate lp:{{
  main _ :- coq.env.begin-module "wleft" none, coq.env.end-module _.
}}.
Elpi Accumulate File derive_hook_for_mutual_wrapper_test.
Elpi Accumulate File derive_core_for_mutual_wrapper_test.
Elpi Accumulate lp:{{
  derivation (indt _) _ ff (derive "noop" (cl\ cl = []) true).

  main _ :-
    D = (parameter "A" maximal {{ Type }} a\
      (minductive "wleft" tt (arity {{ Type }}) l\
      (minductive "wright" tt (arity {{ Type }}) r\
        (mblock [
          [constructor "wleftK" (arity {{ lp:a -> lp:l }})],
          [constructor "wrightK" (arity {{ lp:a -> lp:r }})]
        ])))),
    get-option "module" "" ==> derive.decl+main "wleft" D.
}}.

Module WrapperMutualDeclaration.
  Elpi derive_mutual_wrapper_test.

  Check wright : Type.
  Check wleftK 0 : wleft.
  Check wrightK true : wright.
End WrapperMutualDeclaration.

Module Type MutualBase.
  Include test_derive_corelib.Mutual.Tree.
End MutualBase.

Module Type MutualMapExpected.
  Include MutualBase.
  Definition tree_map : tree -> tree :=
  fix tree_map_rec (x : tree) : tree :=
    match x with
    | node f => node (forest_map_rec f)
    end
  with forest_map_rec (x : forest) : forest :=
    match x with
    | empty => empty
    | cons t f => cons (tree_map_rec t) (forest_map_rec f)
    end
  for
  tree_map_rec.
  Definition forest_map : forest -> forest :=
  fix tree_map_rec (x : tree) : tree :=
    match x with
    | node f => node (forest_map_rec f)
    end
  with forest_map_rec (x : forest) : forest :=
    match x with
    | empty => empty
    | cons t f => cons (tree_map_rec t) (forest_map_rec f)
    end
  for
  forest_map_rec.
End MutualMapExpected.

Module Type MutualLensExpected.
  Include MutualBase.
  (* tree/forest are not records, so lens derives no Coq definitions. *)
End MutualLensExpected.

Module Type MutualLensLawsExpected.
  Include MutualLensExpected.
  (* No lenses means no lens-law constants. *)
End MutualLensLawsExpected.

Module Type MutualParam1Expected.
  Include MutualBase.
  Universe tree_reali_u forest_reali_u.
  Constraint Set < tree_reali_u.
  Constraint Set < forest_reali_u.
  Inductive is_tree : tree -> Type@{tree_reali_u} :=
  | is_node (f : forest) (Pf : is_forest f) : is_tree (node f)
  with is_forest : forest -> Type@{forest_reali_u} :=
  | is_empty : is_forest empty
  | is_cons (t : tree) (Pt : is_tree t)
      (f : forest) (Pf : is_forest f) : is_forest (cons t f).
  Definition reali_is_tree : param1.reali_db tree is_tree :=
  @param1.store_reali _ _ tree is_tree.
  Definition reali_is_forest : param1.reali_db forest is_forest :=
  @param1.store_reali _ _ forest is_forest.
  Definition reali_is_tree_node : param1.reali_db node is_node :=
  @param1.store_reali _ _ node is_node.
  Definition reali_is_forest_empty : param1.reali_db empty is_empty :=
  @param1.store_reali _ _ empty is_empty.
  Definition reali_is_forest_cons : param1.reali_db cons is_cons :=
  @param1.store_reali _ _ cons is_cons.
End MutualParam1Expected.

Module Type MutualParam1CongrExpected.
  Include MutualParam1Expected.
  Definition congr_is_node : forall (x : forest)
         (p1 p2 : is_forest x),
       p1 = p2 ->
       is_node x p1 = is_node x p2 :=
  fun (x : forest) (p1 p2 : is_forest x)
    (e : p1 = p2) =>
  match
    e in _ = i
    return is_node x p1 = is_node x i
  with
  | eq_refl => eq_refl
  end.
  Definition congr_is_empty : is_empty = is_empty :=
  eq_refl.
  Definition congr_is_cons : forall (x : tree)
         (p1 p2 : is_tree x),
       p1 = p2 ->
       forall (x0 : forest)
         (p3 p4 : is_forest x0),
       p3 = p4 ->
       is_cons x p1 x0 p3 =
       is_cons x p2 x0 p4 :=
  fun (x : tree) (p1 p2 : is_tree x)
    (e : p1 = p2) =>
  match
    e in _ = i
    return
      (forall (x0 : forest)
         (p3 p4 : is_forest x0),
       p3 = p4 ->
       is_cons x p1 x0 p3 =
       is_cons x i x0 p4)
  with
  | eq_refl =>
      fun (x0 : forest)
        (p3 p4 : is_forest x0) (e0 : p3 = p4) =>
      match
        e0 in _ = i
        return
          is_cons x p1 x0 p3 =
          is_cons x p1 x0 i
      with
      | eq_refl => eq_refl
      end
  end.
End MutualParam1CongrExpected.

Module Type MutualParam1TrivialExpected.
  Include MutualParam1CongrExpected.
  Definition is_tree_inhab : forall x : tree, is_tree x :=
  fix is_tree_inhab_rec (x : tree) :
      is_tree x :=
    match x as i return is_tree i with
    | node f =>
        is_node f (is_forest_inhab_rec f)
    end
  with is_forest_inhab_rec (x : forest) :
      is_forest x :=
    match x as i return is_forest i with
    | empty => is_empty
    | cons t f =>
        is_cons t (is_tree_inhab_rec t) f
          (is_forest_inhab_rec f)
    end
  for
  is_tree_inhab_rec.
  Definition is_forest_inhab : forall x : forest, is_forest x :=
  fix is_tree_inhab_rec (x : tree) :
      is_tree x :=
    match x as i return is_tree i with
    | node f =>
        is_node f (is_forest_inhab_rec f)
    end
  with is_forest_inhab_rec (x : forest) :
      is_forest x :=
    match x as i return is_forest i with
    | empty => is_empty
    | cons t f =>
        is_cons t (is_tree_inhab_rec t) f
          (is_forest_inhab_rec f)
    end
  for
  is_forest_inhab_rec.
  Definition is_tree_trivial : forall x : tree,
       {u : is_tree x &
       forall v : is_tree x, u = v} :=
  fun x : tree =>
  param1.contracts tree is_tree x
    (is_tree_inhab x)
    ((fix is_tree_trivial_rec
        (x0 : tree) (y : is_tree x0)
        {struct y} : is_tree_inhab x0 = y :=
        match
          y as i in is_tree s1
          return is_tree_inhab s1 = i
        with
        | is_node f Pf =>
            match
              param1.trivial_uniq forest
                is_forest
                (fun x1 : forest =>
                 param1.contracts forest
                   is_forest x1
                   (is_forest_inhab x1)
                   (is_forest_trivial_rec x1))
                f Pf
              in _ = H
              return
                is_node f
                  (param1.trivial_full forest
                     is_forest
                     (fun x1 : forest =>
                      param1.contracts forest
                        is_forest x1
                        (is_forest_inhab x1)
                        (is_forest_trivial_rec x1))
                     f) =
                is_node f H
            with
            | eq_refl => eq_refl
            end
        end
      with is_forest_trivial_rec
        (x0 : forest)
        (y : is_forest x0) {struct y} :
          is_forest_inhab x0 = y :=
        match
          y as i in is_forest s1
          return is_forest_inhab s1 = i
        with
        | is_empty => eq_refl
        | is_cons t Pt f Pf =>
            match
              param1.trivial_uniq forest
                is_forest
                (fun x1 : forest =>
                 param1.contracts forest
                   is_forest x1
                   (is_forest_inhab x1)
                   (is_forest_trivial_rec x1))
                f Pf
              in _ = H
              return
                is_cons t
                  (param1.trivial_full tree
                     is_tree
                     (fun x1 : tree =>
                      param1.contracts tree
                        is_tree x1
                        (is_tree_inhab x1)
                        (is_tree_trivial_rec x1))
                     t)
                  f
                  (param1.trivial_full forest
                     is_forest
                     (fun x1 : forest =>
                      param1.contracts forest
                        is_forest x1
                        (is_forest_inhab x1)
                        (is_forest_trivial_rec x1))
                     f) =
                is_cons t Pt f H
            with
            | eq_refl =>
                match
                  param1.trivial_uniq tree
                    is_tree
                    (fun x1 : tree =>
                     param1.contracts tree
                       is_tree x1
                       (is_tree_inhab x1)
                       (is_tree_trivial_rec x1))
                    t Pt
                  in _ = H
                  return
                    is_cons t
                      (param1.trivial_full tree
                         is_tree
                         (fun x1 : tree =>
                          param1.contracts tree
                            is_tree x1
                            (is_tree_inhab x1)
                            (is_tree_trivial_rec x1))
                         t)
                      f
                      (param1.trivial_full forest
                         is_forest
                         (fun x1 : forest =>
                          param1.contracts forest
                            is_forest x1
                            (is_forest_inhab x1)
                            (is_forest_trivial_rec x1))
                         f) =
                    is_cons t H f
                      (param1.trivial_full forest
                         is_forest
                         (fun x1 : forest =>
                          param1.contracts forest
                            is_forest x1
                            (is_forest_inhab x1)
                            (is_forest_trivial_rec x1))
                         f)
                with
                | eq_refl => eq_refl
                end
            end
        end
      for
      is_tree_trivial_rec) x).
  Definition is_forest_trivial : forall x : forest,
       {u : is_forest x &
       forall v : is_forest x, u = v} :=
  fun x : forest =>
  param1.contracts forest is_forest x
    (is_forest_inhab x)
    ((fix is_tree_trivial_rec
        (x0 : tree) (y : is_tree x0)
        {struct y} : is_tree_inhab x0 = y :=
        match
          y as i in is_tree s1
          return is_tree_inhab s1 = i
        with
        | is_node f Pf =>
            match
              param1.trivial_uniq forest
                is_forest
                (fun x1 : forest =>
                 param1.contracts forest
                   is_forest x1
                   (is_forest_inhab x1)
                   (is_forest_trivial_rec x1))
                f Pf
              in _ = H
              return
                is_node f
                  (param1.trivial_full forest
                     is_forest
                     (fun x1 : forest =>
                      param1.contracts forest
                        is_forest x1
                        (is_forest_inhab x1)
                        (is_forest_trivial_rec x1))
                     f) =
                is_node f H
            with
            | eq_refl => eq_refl
            end
        end
      with is_forest_trivial_rec
        (x0 : forest)
        (y : is_forest x0) {struct y} :
          is_forest_inhab x0 = y :=
        match
          y as i in is_forest s1
          return is_forest_inhab s1 = i
        with
        | is_empty => eq_refl
        | is_cons t Pt f Pf =>
            match
              param1.trivial_uniq forest
                is_forest
                (fun x1 : forest =>
                 param1.contracts forest
                   is_forest x1
                   (is_forest_inhab x1)
                   (is_forest_trivial_rec x1))
                f Pf
              in _ = H
              return
                is_cons t
                  (param1.trivial_full tree
                     is_tree
                     (fun x1 : tree =>
                      param1.contracts tree
                        is_tree x1
                        (is_tree_inhab x1)
                        (is_tree_trivial_rec x1))
                     t)
                  f
                  (param1.trivial_full forest
                     is_forest
                     (fun x1 : forest =>
                      param1.contracts forest
                        is_forest x1
                        (is_forest_inhab x1)
                        (is_forest_trivial_rec x1))
                     f) =
                is_cons t Pt f H
            with
            | eq_refl =>
                match
                  param1.trivial_uniq tree
                    is_tree
                    (fun x1 : tree =>
                     param1.contracts tree
                       is_tree x1
                       (is_tree_inhab x1)
                       (is_tree_trivial_rec x1))
                    t Pt
                  in _ = H
                  return
                    is_cons t
                      (param1.trivial_full tree
                         is_tree
                         (fun x1 : tree =>
                          param1.contracts tree
                            is_tree x1
                            (is_tree_inhab x1)
                            (is_tree_trivial_rec x1))
                         t)
                      f
                      (param1.trivial_full forest
                         is_forest
                         (fun x1 : forest =>
                          param1.contracts forest
                            is_forest x1
                            (is_forest_inhab x1)
                            (is_forest_trivial_rec x1))
                         f) =
                    is_cons t H f
                      (param1.trivial_full forest
                         is_forest
                         (fun x1 : forest =>
                          param1.contracts forest
                            is_forest x1
                            (is_forest_inhab x1)
                            (is_forest_trivial_rec x1))
                         f)
                with
                | eq_refl => eq_refl
                end
            end
        end
      for
      is_forest_trivial_rec) x).
End MutualParam1TrivialExpected.

Module Type MutualParam1FunctorExpected.
  Include MutualParam1Expected.
  Definition is_tree_functor : forall x : tree,
       is_tree x -> is_tree x :=
  fix is_tree_functor_rec
    (x : tree) (x0 : is_tree x) {struct
     x0} : is_tree x :=
    match
      x0 in is_tree s1
      return is_tree s1
    with
    | is_node f Pf => is_node f Pf
    end
  with is_forest_functor_rec
    (x : forest) (x0 : is_forest x)
    {struct x0} : is_forest x :=
    match
      x0 in is_forest s1
      return is_forest s1
    with
    | is_empty => is_empty
    | is_cons t Pt f Pf =>
        is_cons t Pt f Pf
    end
  for
  is_tree_functor_rec.
  Definition is_forest_functor : forall x : forest,
       is_forest x -> is_forest x :=
  fix is_tree_functor_rec
    (x : tree) (x0 : is_tree x) {struct
     x0} : is_tree x :=
    match
      x0 in is_tree s1
      return is_tree s1
    with
    | is_node f Pf => is_node f Pf
    end
  with is_forest_functor_rec
    (x : forest) (x0 : is_forest x)
    {struct x0} : is_forest x :=
    match
      x0 in is_forest s1
      return is_forest s1
    with
    | is_empty => is_empty
    | is_cons t Pt f Pf =>
        is_cons t Pt f Pf
    end
  for
  is_forest_functor_rec.
End MutualParam1FunctorExpected.

Module Type MutualParam2Expected.
  Include MutualBase.
  Inductive tree_R : tree -> tree -> Set :=
  | node_R (f1 f2 : forest) (fR : forest_R f1 f2) :
      tree_R (node f1) (node f2)
  with forest_R : forest -> forest -> Set :=
  | empty_R : forest_R empty empty
  | cons_R (t1 t2 : tree) (tR : tree_R t1 t2)
      (f1 f2 : forest) (fR : forest_R f1 f2) :
      forest_R (cons t1 f1) (cons t2 f2).
  Definition param_tree_R : param2.param_db tree tree
         tree_R :=
  @param2.store_param _ _ _ tree tree tree_R.
  Definition param_forest_R : param2.param_db forest forest
         forest_R :=
  @param2.store_param _ _ _ forest forest forest_R.
  Definition param_node_R : param2.param_db node node
         node_R :=
  @param2.store_param _ _ _ node node node_R.
  Definition param_empty_R : param2.param_db empty empty
         empty_R :=
  @param2.store_param _ _ _ empty empty empty_R.
  Definition param_cons_R : param2.param_db cons cons
         cons_R :=
  @param2.store_param _ _ _ cons cons cons_R.
End MutualParam2Expected.

Module Type MutualInductionExpected.
  Include MutualParam1FunctorExpected.
  Definition tree_induction : forall (P : tree -> Type)
         (P0 : forest -> Type),
       (forall f : forest,
        is_forest f -> P0 f -> P (node f)) ->
       P0 empty ->
       (forall t : tree,
        is_tree t ->
        P t ->
        forall f : forest,
        is_forest f -> P0 f -> P0 (cons t f)) ->
       forall s1 : tree, is_tree s1 -> P s1 :=
  fun (P : tree -> Type) (P0 : forest -> Type)
    (His_node : forall f : forest,
                is_forest f ->
                P0 f -> P (node f))
    (His_empty : P0 empty)
    (His_cons : forall t : tree,
                is_tree t ->
                P t ->
                forall f : forest,
                is_forest f ->
                P0 f -> P0 (cons t f)) =>
  fix is_tree_induction_rec
    (s1 : tree) (H : is_tree s1) {struct H} :
      P s1 :=
    match H in is_tree s2 return P s2 with
    | is_node f Pf =>
        His_node f Pf (is_forest_induction_rec f Pf)
    end
  with is_forest_induction_rec
    (s1 : forest) (H : is_forest s1) {struct H} :
      P0 s1 :=
    match H in is_forest s2 return P0 s2 with
    | is_empty => His_empty
    | is_cons t Pt f Pf =>
        His_cons t Pt (is_tree_induction_rec t Pt) f Pf
          (is_forest_induction_rec f Pf)
    end
  for
  is_tree_induction_rec.
End MutualInductionExpected.

Module Type MutualTagExpected.
  Include MutualBase.
  Definition tree_tag : tree -> BinNums.positive :=
  fun i : tree => match i with
                            | node _ => BinNums.xH
                            end.
  Definition forest_tag : forest -> BinNums.positive :=
  fun i : forest =>
  match i with
  | empty => BinNums.xH
  | cons _ _ => BinNums.xO BinNums.xH
  end.
End MutualTagExpected.

Module Type MutualFieldsExpected.
  Include MutualTagExpected.
  Universe box_tree_node_u box_forest_empty_u box_forest_cons_u.
  Constraint Set < box_tree_node_u.
  Constraint Set < box_forest_empty_u.
  Constraint Set < box_forest_cons_u.
  Record box_tree_node : Type@{box_tree_node_u} := Box_tree_node { Box_tree_node_0 : forest }.
  Record box_forest_empty : Type@{box_forest_empty_u} := Box_forest_empty {}.
  Record box_forest_cons : Type@{box_forest_cons_u} := Box_forest_cons {
    Box_forest_cons_0 : tree;
    Box_forest_cons_1 : forest;
  }.
  Definition tree_fields_t : BinNums.positive -> Type :=
  fun _ : BinNums.positive => box_tree_node.
  Definition tree_fields : forall i : tree,
       tree_fields_t (tree_tag i) :=
  fun i : tree =>
  match
    i as i0 return tree_fields_t (tree_tag i0)
  with
  | node f => {| Box_tree_node_0 := f |}
  end.
  Definition tree_construct : BinNums.positive ->
       box_tree_node -> option tree :=
  fun (_ : BinNums.positive) (b : box_tree_node) =>
  match b with
  | {| Box_tree_node_0 := Box_tree_node_0 |} =>
      Some (node Box_tree_node_0)
  end.
  Parameter tree_constructP : forall i : tree,
       tree_construct (tree_tag i)
         (tree_fields i) =
       Some i.
  Definition forest_fields_t : BinNums.positive -> Type :=
  fun p : BinNums.positive =>
  match p with
  | BinNums.xI _ => unit
  | BinNums.xO _ => box_forest_cons
  | BinNums.xH => box_forest_empty
  end.
  Definition forest_fields : forall i : forest,
       forest_fields_t (forest_tag i) :=
  fun i : forest =>
  match
    i as i0 return forest_fields_t (forest_tag i0)
  with
  | empty => Box_forest_empty
  | cons t f =>
      {|
        Box_forest_cons_0 := t;
        Box_forest_cons_1 := f
      |}
  end.
  Definition forest_construct : forall p : BinNums.positive,
       forest_fields_t p -> option forest :=
  fun p : BinNums.positive =>
  match
    p as i return forest_fields_t i -> option forest
  with
  | BinNums.xI _ => fun _ : unit => None
  | BinNums.xO _ =>
      fun b : box_forest_cons =>
      match b with
      | {|
          Box_forest_cons_0 := Box_forest_cons_0;
          Box_forest_cons_1 := Box_forest_cons_1
        |} => Some (cons Box_forest_cons_0 Box_forest_cons_1)
      end
  | BinNums.xH =>
      fun _ : box_forest_empty => Some empty
  end.
  Parameter forest_constructP : forall i : forest,
       forest_construct (forest_tag i)
         (forest_fields i) =
       Some i.
End MutualFieldsExpected.

Module Type MutualEqbExpected.
  Include MutualFieldsExpected.
  Definition tree_eqb : tree -> tree -> bool :=
  fix tree (x1 x2 : tree) {struct x1} : bool :=
    match x1 with
    | node f =>
        eqb_core_defs.eqb_body (tagB:=tree_tag)
          (fields_tA:=fun _ : BinNums.positive => box_tree_node)
          (fields_tB:=tree_fields_t) tree_fields
          (fun (_ : BinNums.positive) (a b : box_tree_node) =>
           match a with
           | {| Box_tree_node_0 := Box_tree_node_0 |} =>
               match b with
               | {| Box_tree_node_0 := Box_tree_node_1 |} =>
                   (forest Box_tree_node_0 Box_tree_node_1 && true)%bool
               end
           end)
          (t1:=tree_tag (node f))
          {| Box_tree_node_0 := f |} x2
    end
  with forest (x1 x2 : forest) {struct x1} : bool :=
    match x1 with
    | empty =>
        eqb_core_defs.eqb_body (tagB:=forest_tag)
          (fields_tA:=forest_fields_t)
          (fields_tB:=forest_fields_t) forest_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               forest_fields_t i ->
               forest_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_forest_cons =>
               match a with
               | {|
                   Box_forest_cons_0 := Box_forest_cons_0;
                   Box_forest_cons_1 := Box_forest_cons_1
                 |} =>
                   match b with
                   | {|
                       Box_forest_cons_0 := Box_forest_cons_2;
                       Box_forest_cons_1 := Box_forest_cons_3
                     |} =>
                       (tree Box_forest_cons_0 Box_forest_cons_2 &&
                        (forest Box_forest_cons_1 Box_forest_cons_3 && true))%bool
                   end
               end
           | BinNums.xH => fun _ _ : box_forest_empty => true
           end)
          (t1:=forest_tag empty) Box_forest_empty
          x2
    | cons t f =>
        eqb_core_defs.eqb_body (tagB:=forest_tag)
          (fields_tA:=forest_fields_t)
          (fields_tB:=forest_fields_t) forest_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               forest_fields_t i ->
               forest_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_forest_cons =>
               match a with
               | {|
                   Box_forest_cons_0 := Box_forest_cons_0;
                   Box_forest_cons_1 := Box_forest_cons_1
                 |} =>
                   match b with
                   | {|
                       Box_forest_cons_0 := Box_forest_cons_2;
                       Box_forest_cons_1 := Box_forest_cons_3
                     |} =>
                       (tree Box_forest_cons_0 Box_forest_cons_2 &&
                        (forest Box_forest_cons_1 Box_forest_cons_3 && true))%bool
                   end
               end
           | BinNums.xH => fun _ _ : box_forest_empty => true
           end)
          (t1:=forest_tag (cons t f))
          {|
            Box_forest_cons_0 := t; Box_forest_cons_1 := f
          |} x2
    end
  for
  tree.
  Definition forest_eqb : forest -> forest -> bool :=
  fix tree (x1 x2 : tree) {struct x1} : bool :=
    match x1 with
    | node f =>
        eqb_core_defs.eqb_body (tagB:=tree_tag)
          (fields_tA:=fun _ : BinNums.positive => box_tree_node)
          (fields_tB:=tree_fields_t) tree_fields
          (fun (_ : BinNums.positive) (a b : box_tree_node) =>
           match a with
           | {| Box_tree_node_0 := Box_tree_node_0 |} =>
               match b with
               | {| Box_tree_node_0 := Box_tree_node_1 |} =>
                   (forest Box_tree_node_0 Box_tree_node_1 && true)%bool
               end
           end)
          (t1:=tree_tag (node f))
          {| Box_tree_node_0 := f |} x2
    end
  with forest (x1 x2 : forest) {struct x1} : bool :=
    match x1 with
    | empty =>
        eqb_core_defs.eqb_body (tagB:=forest_tag)
          (fields_tA:=forest_fields_t)
          (fields_tB:=forest_fields_t) forest_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               forest_fields_t i ->
               forest_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_forest_cons =>
               match a with
               | {|
                   Box_forest_cons_0 := Box_forest_cons_0;
                   Box_forest_cons_1 := Box_forest_cons_1
                 |} =>
                   match b with
                   | {|
                       Box_forest_cons_0 := Box_forest_cons_2;
                       Box_forest_cons_1 := Box_forest_cons_3
                     |} =>
                       (tree Box_forest_cons_0 Box_forest_cons_2 &&
                        (forest Box_forest_cons_1 Box_forest_cons_3 && true))%bool
                   end
               end
           | BinNums.xH => fun _ _ : box_forest_empty => true
           end)
          (t1:=forest_tag empty) Box_forest_empty
          x2
    | cons t f =>
        eqb_core_defs.eqb_body (tagB:=forest_tag)
          (fields_tA:=forest_fields_t)
          (fields_tB:=forest_fields_t) forest_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               forest_fields_t i ->
               forest_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_forest_cons =>
               match a with
               | {|
                   Box_forest_cons_0 := Box_forest_cons_0;
                   Box_forest_cons_1 := Box_forest_cons_1
                 |} =>
                   match b with
                   | {|
                       Box_forest_cons_0 := Box_forest_cons_2;
                       Box_forest_cons_1 := Box_forest_cons_3
                     |} =>
                       (tree Box_forest_cons_0 Box_forest_cons_2 &&
                        (forest Box_forest_cons_1 Box_forest_cons_3 && true))%bool
                   end
               end
           | BinNums.xH => fun _ _ : box_forest_empty => true
           end)
          (t1:=forest_tag (cons t f))
          {|
            Box_forest_cons_0 := t; Box_forest_cons_1 := f
          |} x2
    end
  for
  forest.
  Definition tree_eqb_fields : (tree -> tree -> bool) ->
       BinNums.positive ->
       box_tree_node -> box_tree_node -> bool :=
  fun (_ : tree -> tree -> bool) 
    (_ : BinNums.positive) (a b : box_tree_node) =>
  match a with
  | {| Box_tree_node_0 := Box_tree_node_0 |} =>
      match b with
      | {| Box_tree_node_0 := Box_tree_node_1 |} =>
          (forest_eqb Box_tree_node_0 Box_tree_node_1 && true)%bool
      end
  end.
  Definition forest_eqb_fields : (forest -> forest -> bool) ->
       forall x : BinNums.positive,
       forest_fields_t x -> forest_fields_t x -> bool :=
  fun (rec : forest -> forest -> bool)
    (x : BinNums.positive) =>
  match
    x as i
    return forest_fields_t i -> forest_fields_t i -> bool
  with
  | BinNums.xI _ => fun _ _ : unit => true
  | BinNums.xO _ =>
      fun a b : box_forest_cons =>
      match a with
      | {|
          Box_forest_cons_0 := Box_forest_cons_0;
          Box_forest_cons_1 := Box_forest_cons_1
        |} =>
          match b with
          | {|
              Box_forest_cons_0 := Box_forest_cons_2;
              Box_forest_cons_1 := Box_forest_cons_3
            |} =>
              (tree_eqb Box_forest_cons_0 Box_forest_cons_2 &&
               (rec Box_forest_cons_1 Box_forest_cons_3 && true))%bool
          end
      end
  | BinNums.xH => fun _ _ : box_forest_empty => true
  end.
End MutualEqbExpected.

Module Type MutualEqbCorrectExpected.
  Include MutualEqbExpected.
  Universe tree_reali_u forest_reali_u.
  Constraint Set < tree_reali_u.
  Constraint Set < forest_reali_u.
  Inductive is_tree : tree -> Type@{tree_reali_u} :=
  | is_node (f : forest) (Pf : is_forest f) : is_tree (node f)
  with is_forest : forest -> Type@{forest_reali_u} :=
  | is_empty : is_forest empty
  | is_cons (t : tree) (Pt : is_tree t)
      (f : forest) (Pf : is_forest f) : is_forest (cons t f).
  Definition is_tree_inhab : forall x : tree, is_tree x :=
  fix is_tree_inhab_rec (x : tree) :
      is_tree x :=
    match x as i return is_tree i with
    | node f =>
        is_node f (is_forest_inhab_rec f)
    end
  with is_forest_inhab_rec (x : forest) :
      is_forest x :=
    match x as i return is_forest i with
    | empty => is_empty
    | cons t f =>
        is_cons t (is_tree_inhab_rec t) f
          (is_forest_inhab_rec f)
    end
  for
  is_tree_inhab_rec.
  Definition is_forest_inhab : forall x : forest, is_forest x :=
  fix is_tree_inhab_rec (x : tree) :
      is_tree x :=
    match x as i return is_tree i with
    | node f =>
        is_node f (is_forest_inhab_rec f)
    end
  with is_forest_inhab_rec (x : forest) :
      is_forest x :=
    match x as i return is_forest i with
    | empty => is_empty
    | cons t f =>
        is_cons t (is_tree_inhab_rec t) f
          (is_forest_inhab_rec f)
    end
  for
  is_forest_inhab_rec.
  Definition tree_induction : forall (P : tree -> Type)
         (P0 : forest -> Type),
       (forall f : forest,
        is_forest f -> P0 f -> P (node f)) ->
       P0 empty ->
       (forall t : tree,
        is_tree t ->
        P t ->
        forall f : forest,
        is_forest f ->
        P0 f -> P0 (cons t f)) ->
       forall s1 : tree, is_tree s1 -> P s1 :=
  fun (P : tree -> Type)
    (P0 : forest -> Type)
    (His_node : forall f : forest,
                is_forest f ->
                P0 f -> P (node f))
    (His_empty : P0 empty)
    (His_cons : forall t : tree,
                is_tree t ->
                P t ->
                forall f : forest,
                is_forest f ->
                P0 f -> P0 (cons t f)) =>
  fix is_tree_induction_rec
    (s1 : tree) (H : is_tree s1) {struct H} :
      P s1 :=
    match H in is_tree s2 return P s2 with
    | is_node f Pf =>
        His_node f Pf (is_forest_induction_rec f Pf)
    end
  with is_forest_induction_rec
    (s1 : forest) (H : is_forest s1) {struct
     H} : P0 s1 :=
    match H in is_forest s2 return P0 s2 with
    | is_empty => His_empty
    | is_cons t Pt f Pf =>
        His_cons t Pt (is_tree_induction_rec t Pt) f Pf
          (is_forest_induction_rec f Pf)
    end
  for
  is_tree_induction_rec.
  Definition forest_induction : forall (P : tree -> Type)
         (P0 : forest -> Type),
       (forall f : forest,
        is_forest f -> P0 f -> P (node f)) ->
       P0 empty ->
       (forall t : tree,
        is_tree t ->
        P t ->
        forall f : forest,
        is_forest f ->
        P0 f -> P0 (cons t f)) ->
       forall s1 : forest,
       is_forest s1 -> P0 s1 :=
  fun (P : tree -> Type)
    (P0 : forest -> Type)
    (His_node : forall f : forest,
                is_forest f ->
                P0 f -> P (node f))
    (His_empty : P0 empty)
    (His_cons : forall t : tree,
                is_tree t ->
                P t ->
                forall f : forest,
                is_forest f ->
                P0 f -> P0 (cons t f)) =>
  fix is_tree_induction_rec
    (s1 : tree) (H : is_tree s1) {struct H} :
      P s1 :=
    match H in is_tree s2 return P s2 with
    | is_node f Pf =>
        His_node f Pf (is_forest_induction_rec f Pf)
    end
  with is_forest_induction_rec
    (s1 : forest) (H : is_forest s1) {struct
     H} : P0 s1 :=
    match H in is_forest s2 return P0 s2 with
    | is_empty => His_empty
    | is_cons t Pt f Pf =>
        His_cons t Pt (is_tree_induction_rec t Pt) f Pf
          (is_forest_induction_rec f Pf)
    end
  for
  is_forest_induction_rec.
  Parameter tree_eqb_correct : forall x : tree, @eqb_correct_on tree tree_eqb x.
  Parameter forest_eqb_correct : forall x : forest, @eqb_correct_on forest forest_eqb x.
  Parameter tree_eqb_refl : forall x : tree, @eqb_refl_on tree tree_eqb x.
  Parameter forest_eqb_refl : forall x : forest, @eqb_refl_on forest forest_eqb x.
End MutualEqbCorrectExpected.

Module Type MutualEqbOKExpected.
  Include MutualEqbCorrectExpected.
  Parameter tree_eqb_OK : forall x1 x2 : tree, reflect (@eq tree x1 x2) (tree_eqb x1 x2).
  Parameter forest_eqb_OK : forall x1 x2 : forest, reflect (@eq forest x1 x2) (forest_eqb x1 x2).
  Parameter tree_eqb_OK_sumbool : forall x y : tree, sumbool (@eq tree x y) (not (@eq tree x y)).
  Parameter forest_eqb_OK_sumbool : forall x y : forest, sumbool (@eq forest x y) (not (@eq forest x y)).
End MutualEqbOKExpected.

Module Type MutualIsKExpected.
  Include MutualBase.
  Definition tree_is_node : tree -> bool :=
  fun i : tree => match i with
                            | node _ => true
                            end.
  Definition forest_is_empty : forest -> bool :=
  fun i : forest =>
  match i with
  | empty => true
  | cons _ _ => false
  end.
  Definition forest_is_cons : forest -> bool :=
  fun i : forest =>
  match i with
  | empty => false
  | cons _ _ => true
  end.
End MutualIsKExpected.

Module Type MutualProjKExpected.
  Include MutualBase.
  Definition tree_projnode1 : forest -> tree -> forest :=
  fun (_ : forest) (i : tree) =>
  match i with
  | node f0 => f0
  end.
  Definition forest_projcons1 : tree ->
       forest -> forest -> tree :=
  fun (t : tree) (_ i : forest) =>
  match i with
  | empty => t
  | cons t0 _ => t0
  end.
  Definition forest_projcons2 : tree ->
       forest -> forest -> forest :=
  fun (_ : tree) (f i : forest) =>
  match i with
  | empty => f
  | cons _ f0 => f0
  end.
End MutualProjKExpected.

Module Type MutualBcongrExpected.
  Include MutualProjKExpected.
  Parameter tree_bcongr_node : forall (x y : forest) (b : bool),
       reflect (x = y) b ->
       reflect (node x = node y) b.
  Parameter forest_bcongr_empty : reflect (empty = empty) true.
  Parameter forest_bcongr_cons : forall (x y : tree) (b : bool),
       reflect (x = y) b ->
       forall (x0 y0 : forest) (b0 : bool),
       reflect (x0 = y0) b0 ->
       reflect (cons x x0 = cons y y0) (b && b0).
End MutualBcongrExpected.

Module Type ParametrizedMutualBase.
  Include test_derive_corelib.Mutual.ParametrizedTree.
End ParametrizedMutualBase.

Module Type ParametrizedMutualMapExpected.
  Include ParametrizedMutualBase.
  Definition ptree_map : forall A1 A2 : Type,
       (A1 -> A2) ->
       ptree A1 -> ptree A2 :=
  fun (A1 A2 : Type) (Af : A1 -> A2) =>
  fix ptree_map_rec (x : ptree A1) :
      ptree A2 :=
    match x with
    | pnode _ x0 f =>
        pnode A2 (Af x0) (pforest_map_rec f)
    end
  with pforest_map_rec (x : pforest A1) :
      pforest A2 :=
    match x with
    | pempty _ => pempty A2
    | pcons _ t f =>
        pcons A2 (ptree_map_rec t) (pforest_map_rec f)
    end
  for
  ptree_map_rec.
  Definition pforest_map : forall A1 A2 : Type,
       (A1 -> A2) ->
       pforest A1 -> pforest A2 :=
  fun (A1 A2 : Type) (Af : A1 -> A2) =>
  fix ptree_map_rec (x : ptree A1) :
      ptree A2 :=
    match x with
    | pnode _ x0 f =>
        pnode A2 (Af x0) (pforest_map_rec f)
    end
  with pforest_map_rec (x : pforest A1) :
      pforest A2 :=
    match x with
    | pempty _ => pempty A2
    | pcons _ t f =>
        pcons A2 (ptree_map_rec t) (pforest_map_rec f)
    end
  for
  pforest_map_rec.
End ParametrizedMutualMapExpected.

Module Type ParametrizedMutualLensExpected.
  Include ParametrizedMutualBase.
  (* ptree/pforest are not records, so lens derives no Coq definitions. *)
End ParametrizedMutualLensExpected.

Module Type ParametrizedMutualLensLawsExpected.
  Include ParametrizedMutualLensExpected.
  (* No lenses means no lens-law constants. *)
End ParametrizedMutualLensLawsExpected.

Module Type ParametrizedMutualParam1Expected.
  Include ParametrizedMutualBase.
  Universe is_ptree_u0 is_ptree_u1 is_ptree_u4.
  Inductive is_ptree (A : Type) (PA : A -> Type@{is_ptree_u0}) : ptree A -> Type@{is_ptree_u1} :=
  | is_pnode : forall (x : A), PA x ->
      forall f : pforest A, is_pforest f -> is_ptree (@pnode A x f)
  with is_pforest (A : Type) (PA : A -> Type@{is_ptree_u0}) : pforest A -> Type@{is_ptree_u4} :=
  | is_pempty : is_pforest (@pempty A)
  | is_pcons : forall (t : ptree A), is_ptree t ->
      forall f : pforest A, is_pforest f ->
      is_pforest (@pcons A t f).
  Definition reali_is_ptree : param1.reali_db ptree
         is_ptree :=
  @param1.store_reali _ _ ptree is_ptree.
  Definition reali_is_pforest : param1.reali_db pforest
         is_pforest :=
  @param1.store_reali _ _ pforest is_pforest.
  Definition reali_is_ptree_pnode : param1.reali_db pnode
         is_pnode :=
  @param1.store_reali _ _ pnode is_pnode.
  Definition reali_is_pforest_pempty : param1.reali_db pempty
         is_pempty :=
  @param1.store_reali _ _ pempty is_pempty.
  Definition reali_is_pforest_pcons : param1.reali_db pcons
         is_pcons :=
  @param1.store_reali _ _ pcons is_pcons.
End ParametrizedMutualParam1Expected.

Module Type ParametrizedMutualParam1CongrExpected.
  Include ParametrizedMutualParam1Expected.
  Definition congr_is_pnode : forall (x : Type) (p : x -> Type) (x0 : x) (p1 p2 : p x0),
       p1 = p2 ->
       forall (x1 : pforest x)
         (p3 p4 : is_pforest x p x1),
       p3 = p4 ->
       is_pnode x p x0 p1 x1 p3 =
       is_pnode x p x0 p2 x1 p4 :=
  fun (x : Type) (p : x -> Type) (x0 : x) (p1 p2 : p x0) (e : p1 = p2) =>
  match
    e in _ = i
    return
      (forall (x1 : pforest x)
         (p3 p4 : is_pforest x p x1),
       p3 = p4 ->
       is_pnode x p x0 p1 x1 p3 =
       is_pnode x p x0 i x1 p4)
  with
  | eq_refl =>
      fun (x1 : pforest x)
        (p3 p4 : is_pforest x p x1)
        (e0 : p3 = p4) =>
      match
        e0 in _ = i
        return
          is_pnode x p x0 p1 x1 p3 =
          is_pnode x p x0 p1 x1 i
      with
      | eq_refl => eq_refl
      end
  end.
  Definition congr_is_pempty : forall (x : Type) (p : x -> Type),
       is_pempty x p =
       is_pempty x p :=
  fun (x : Type) (p : x -> Type) => eq_refl.
  Definition congr_is_pcons : forall (x : Type) (p : x -> Type)
         (x0 : ptree x)
         (p1 p2 : is_ptree x p x0),
       p1 = p2 ->
       forall (x1 : pforest x)
         (p3 p4 : is_pforest x p x1),
       p3 = p4 ->
       is_pcons x p x0 p1 x1 p3 =
       is_pcons x p x0 p2 x1 p4 :=
  fun (x : Type) (p : x -> Type) (x0 : ptree x)
    (p1 p2 : is_ptree x p x0) 
    (e : p1 = p2) =>
  match
    e in _ = i
    return
      (forall (x1 : pforest x)
         (p3 p4 : is_pforest x p x1),
       p3 = p4 ->
       is_pcons x p x0 p1 x1 p3 =
       is_pcons x p x0 i x1 p4)
  with
  | eq_refl =>
      fun (x1 : pforest x)
        (p3 p4 : is_pforest x p x1)
        (e0 : p3 = p4) =>
      match
        e0 in _ = i
        return
          is_pcons x p x0 p1 x1 p3 =
          is_pcons x p x0 p1 x1 i
      with
      | eq_refl => eq_refl
      end
  end.
End ParametrizedMutualParam1CongrExpected.

Module Type ParametrizedMutualParam1FunctorExpected.
  Include ParametrizedMutualParam1Expected.
  Definition is_ptree_functor : forall (A : Type) (PA PB : A -> Type),
       (forall x : A, PA x -> PB x) ->
       forall x : ptree A, is_ptree A PA x -> is_ptree A PB x :=
fun (a : Type) (pa pb : a -> Type) (f : forall x : a, pa x -> pb x) =>
fix is_ptree_functor_rec (x : ptree a) (x0 : is_ptree a pa x) {struct x0} : is_ptree a pb x :=
  match x0 in is_ptree _ _ s1 return is_ptree a pb s1 with
  | is_pnode _ _ x1 Px f0 Pf => is_pnode a pb x1 (f x1 Px) f0 (is_pforest_functor_rec f0 Pf)
  end
with is_pforest_functor_rec (x : pforest a) (x0 : is_pforest a pa x) {struct x0} : is_pforest a pb x :=
  match x0 in is_pforest _ _ s1 return is_pforest a pb s1 with
  | is_pempty _ _ => is_pempty a pb
  | is_pcons _ _ t Pt f0 Pf => is_pcons a pb t (is_ptree_functor_rec t Pt) f0 (is_pforest_functor_rec f0 Pf)
  end
for
is_ptree_functor_rec.
  Definition is_pforest_functor : forall (A : Type) (PA PB : A -> Type),
       (forall x : A, PA x -> PB x) ->
       forall x : pforest A, is_pforest A PA x -> is_pforest A PB x :=
fun (a : Type) (pa pb : a -> Type) (f : forall x : a, pa x -> pb x) =>
fix is_ptree_functor_rec (x : ptree a) (x0 : is_ptree a pa x) {struct x0} : is_ptree a pb x :=
  match x0 in is_ptree _ _ s1 return is_ptree a pb s1 with
  | is_pnode _ _ x1 Px f0 Pf => is_pnode a pb x1 (f x1 Px) f0 (is_pforest_functor_rec f0 Pf)
  end
with is_pforest_functor_rec (x : pforest a) (x0 : is_pforest a pa x) {struct x0} : is_pforest a pb x :=
  match x0 in is_pforest _ _ s1 return is_pforest a pb s1 with
  | is_pempty _ _ => is_pempty a pb
  | is_pcons _ _ t Pt f0 Pf => is_pcons a pb t (is_ptree_functor_rec t Pt) f0 (is_pforest_functor_rec f0 Pf)
  end
for
is_pforest_functor_rec.
End ParametrizedMutualParam1FunctorExpected.

Module Type ParametrizedMutualParam1TrivialExpected.
  Include ParametrizedMutualParam1CongrExpected.
  Definition is_ptree_inhab : forall (A : Type) (PA : A -> Type), param1.full A PA -> forall x : ptree A, is_ptree A PA x :=
fun (A : Type) (PA : A -> Type) (H : full A PA) =>
fix is_ptree_inhab_rec (x : ptree A) : is_ptree A PA x :=
  match x as i return is_ptree A PA i with
  | pnode _ x0 f => is_pnode A PA x0 (H x0) f (is_pforest_inhab_rec f)
  end
with is_pforest_inhab_rec (x : pforest A) : is_pforest A PA x :=
  match x as i return is_pforest A PA i with
  | pempty _ => is_pempty A PA
  | pcons _ t f => is_pcons A PA t (is_ptree_inhab_rec t) f (is_pforest_inhab_rec f)
  end
for
is_ptree_inhab_rec.
  Definition is_pforest_inhab : forall (A : Type) (PA : A -> Type), param1.full A PA -> forall x : pforest A, is_pforest A PA x :=
fun (A : Type) (PA : A -> Type) (H : full A PA) =>
fix is_ptree_inhab_rec (x : ptree A) : is_ptree A PA x :=
  match x as i return is_ptree A PA i with
  | pnode _ x0 f => is_pnode A PA x0 (H x0) f (is_pforest_inhab_rec f)
  end
with is_pforest_inhab_rec (x : pforest A) : is_pforest A PA x :=
  match x as i return is_pforest A PA i with
  | pempty _ => is_pempty A PA
  | pcons _ t f => is_pcons A PA t (is_ptree_inhab_rec t) f (is_pforest_inhab_rec f)
  end
for
is_pforest_inhab_rec.
  Definition is_ptree_trivial : forall (A : Type) (PA : A -> Type),
       param1.trivial A PA -> forall x : ptree A, {u : is_ptree A PA x & forall v : is_ptree A PA x, u = v} :=
fun (A : Type) (PA : A -> Type) (H : trivial A PA) (x : ptree A) =>
contracts (ptree A) (is_ptree A PA) x (is_ptree_inhab A PA (trivial_full A PA H) x)
  ((fix is_ptree_trivial_rec (x0 : ptree A) (y : is_ptree A PA x0) {struct y} :
        is_ptree_inhab A PA (trivial_full A PA H) x0 = y :=
      match y as i in is_ptree _ _ s1 return is_ptree_inhab A PA (trivial_full A PA H) s1 = i with
      | is_pnode _ _ x1 Px f Pf =>
          match
            trivial_uniq (pforest A) (is_pforest A PA)
              (fun x2 : pforest A =>
               contracts (pforest A) (is_pforest A PA) x2 (is_pforest_inhab A PA (trivial_full A PA H) x2)
                 (is_pforest_trivial_rec x2))
              f Pf
            in _ = H0
            return
              is_pnode A PA x1 (trivial_full A PA H x1) f
                (trivial_full (pforest A) (is_pforest A PA)
                   (fun x2 : pforest A =>
                    contracts (pforest A) (is_pforest A PA) x2
                      (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                   f) =
              is_pnode A PA x1 Px f H0
          with
          | eq_refl =>
              match
                trivial_uniq A PA H x1 Px in _ = H0
                return
                  is_pnode A PA x1 (trivial_full A PA H x1) f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x2 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x2
                          (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                       f) =
                  is_pnode A PA x1 H0 f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x2 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x2
                          (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                       f)
              with
              | eq_refl => eq_refl
              end
          end
      end
    with is_pforest_trivial_rec (x0 : pforest A) (y : is_pforest A PA x0) {struct y} :
        is_pforest_inhab A PA (trivial_full A PA H) x0 = y :=
      match y as i in is_pforest _ _ s1 return is_pforest_inhab A PA (trivial_full A PA H) s1 = i with
      | is_pempty _ _ => eq_refl
      | is_pcons _ _ t Pt f Pf =>
          match
            trivial_uniq (pforest A) (is_pforest A PA)
              (fun x1 : pforest A =>
               contracts (pforest A) (is_pforest A PA) x1 (is_pforest_inhab A PA (trivial_full A PA H) x1)
                 (is_pforest_trivial_rec x1))
              f Pf
            in _ = H0
            return
              is_pcons A PA t
                (trivial_full (ptree A) (is_ptree A PA)
                   (fun elpi_ctx_entry_11_ : ptree A =>
                    contracts (ptree A) (is_ptree A PA) elpi_ctx_entry_11_
                      (is_ptree_inhab A PA (trivial_full A PA H) elpi_ctx_entry_11_)
                      (is_ptree_trivial_rec elpi_ctx_entry_11_))
                   t)
                f
                (trivial_full (pforest A) (is_pforest A PA)
                   (fun x1 : pforest A =>
                    contracts (pforest A) (is_pforest A PA) x1
                      (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                   f) =
              is_pcons A PA t Pt f H0
          with
          | eq_refl =>
              match
                trivial_uniq (ptree A) (is_ptree A PA)
                  (fun x1 : ptree A =>
                   contracts (ptree A) (is_ptree A PA) x1 (is_ptree_inhab A PA (trivial_full A PA H) x1)
                     (is_ptree_trivial_rec x1))
                  t Pt
                in _ = H0
                return
                  is_pcons A PA t
                    (trivial_full (ptree A) (is_ptree A PA)
                       (fun elpi_ctx_entry_11_ : ptree A =>
                        contracts (ptree A) (is_ptree A PA) elpi_ctx_entry_11_
                          (is_ptree_inhab A PA (trivial_full A PA H) elpi_ctx_entry_11_)
                          (is_ptree_trivial_rec elpi_ctx_entry_11_))
                       t)
                    f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x1 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x1
                          (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                       f) =
                  is_pcons A PA t H0 f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x1 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x1
                          (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                       f)
              with
              | eq_refl => eq_refl
              end
          end
      end
    for
    is_ptree_trivial_rec) x).
  Definition is_pforest_trivial : forall (A : Type) (PA : A -> Type),
       param1.trivial A PA -> forall x : pforest A, {u : is_pforest A PA x & forall v : is_pforest A PA x, u = v} :=
fun (A : Type) (PA : A -> Type) (H : trivial A PA) (x : pforest A) =>
contracts (pforest A) (is_pforest A PA) x (is_pforest_inhab A PA (trivial_full A PA H) x)
  ((fix is_ptree_trivial_rec (x0 : ptree A) (y : is_ptree A PA x0) {struct y} :
        is_ptree_inhab A PA (trivial_full A PA H) x0 = y :=
      match y as i in is_ptree _ _ s1 return is_ptree_inhab A PA (trivial_full A PA H) s1 = i with
      | is_pnode _ _ x1 Px f Pf =>
          match
            trivial_uniq (pforest A) (is_pforest A PA)
              (fun x2 : pforest A =>
               contracts (pforest A) (is_pforest A PA) x2 (is_pforest_inhab A PA (trivial_full A PA H) x2)
                 (is_pforest_trivial_rec x2))
              f Pf
            in _ = H0
            return
              is_pnode A PA x1 (trivial_full A PA H x1) f
                (trivial_full (pforest A) (is_pforest A PA)
                   (fun x2 : pforest A =>
                    contracts (pforest A) (is_pforest A PA) x2
                      (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                   f) =
              is_pnode A PA x1 Px f H0
          with
          | eq_refl =>
              match
                trivial_uniq A PA H x1 Px in _ = H0
                return
                  is_pnode A PA x1 (trivial_full A PA H x1) f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x2 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x2
                          (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                       f) =
                  is_pnode A PA x1 H0 f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x2 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x2
                          (is_pforest_inhab A PA (trivial_full A PA H) x2) (is_pforest_trivial_rec x2))
                       f)
              with
              | eq_refl => eq_refl
              end
          end
      end
    with is_pforest_trivial_rec (x0 : pforest A) (y : is_pforest A PA x0) {struct y} :
        is_pforest_inhab A PA (trivial_full A PA H) x0 = y :=
      match y as i in is_pforest _ _ s1 return is_pforest_inhab A PA (trivial_full A PA H) s1 = i with
      | is_pempty _ _ => eq_refl
      | is_pcons _ _ t Pt f Pf =>
          match
            trivial_uniq (pforest A) (is_pforest A PA)
              (fun x1 : pforest A =>
               contracts (pforest A) (is_pforest A PA) x1 (is_pforest_inhab A PA (trivial_full A PA H) x1)
                 (is_pforest_trivial_rec x1))
              f Pf
            in _ = H0
            return
              is_pcons A PA t
                (trivial_full (ptree A) (is_ptree A PA)
                   (fun elpi_ctx_entry_11_ : ptree A =>
                    contracts (ptree A) (is_ptree A PA) elpi_ctx_entry_11_
                      (is_ptree_inhab A PA (trivial_full A PA H) elpi_ctx_entry_11_)
                      (is_ptree_trivial_rec elpi_ctx_entry_11_))
                   t)
                f
                (trivial_full (pforest A) (is_pforest A PA)
                   (fun x1 : pforest A =>
                    contracts (pforest A) (is_pforest A PA) x1
                      (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                   f) =
              is_pcons A PA t Pt f H0
          with
          | eq_refl =>
              match
                trivial_uniq (ptree A) (is_ptree A PA)
                  (fun x1 : ptree A =>
                   contracts (ptree A) (is_ptree A PA) x1 (is_ptree_inhab A PA (trivial_full A PA H) x1)
                     (is_ptree_trivial_rec x1))
                  t Pt
                in _ = H0
                return
                  is_pcons A PA t
                    (trivial_full (ptree A) (is_ptree A PA)
                       (fun elpi_ctx_entry_11_ : ptree A =>
                        contracts (ptree A) (is_ptree A PA) elpi_ctx_entry_11_
                          (is_ptree_inhab A PA (trivial_full A PA H) elpi_ctx_entry_11_)
                          (is_ptree_trivial_rec elpi_ctx_entry_11_))
                       t)
                    f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x1 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x1
                          (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                       f) =
                  is_pcons A PA t H0 f
                    (trivial_full (pforest A) (is_pforest A PA)
                       (fun x1 : pforest A =>
                        contracts (pforest A) (is_pforest A PA) x1
                          (is_pforest_inhab A PA (trivial_full A PA H) x1) (is_pforest_trivial_rec x1))
                       f)
              with
              | eq_refl => eq_refl
              end
          end
      end
    for
    is_pforest_trivial_rec) x).
End ParametrizedMutualParam1TrivialExpected.

Module Type ParametrizedMutualInductionExpected.
  Include ParametrizedMutualParam1FunctorExpected.
  Definition ptree_induction : forall (A : Type) (PA : A -> Type)
         (P : ptree A -> Type) (P0 : pforest A -> Type),
       (forall (x : A), PA x -> forall f : pforest A,
        is_pforest A PA f -> P0 f -> P (pnode A x f)) ->
       P0 (pempty A) ->
       (forall t : ptree A, is_ptree A PA t -> P t -> forall f : pforest A,
        is_pforest A PA f -> P0 f -> P0 (pcons A t f)) ->
       forall s1 : ptree A, is_ptree A PA s1 -> P s1 :=
fun (A : Type) (PA : A -> Type) (P : ptree A -> Type) (P0 : pforest A -> Type)
  (His_pnode : forall x : A, PA x -> forall f : pforest A, is_pforest A PA f -> P0 f -> P (pnode A x f))
  (His_pempty : P0 (pempty A))
  (His_pcons : forall t : ptree A,
               is_ptree A PA t -> P t -> forall f : pforest A, is_pforest A PA f -> P0 f -> P0 (pcons A t f)) =>
fix is_ptree_induction_rec (s1 : ptree A) (H : is_ptree A PA s1) {struct H} : P s1 :=
  match H in is_ptree _ _ s2 return P s2 with
  | is_pnode _ _ x Px f Pf => His_pnode x Px f Pf (is_pforest_induction_rec f Pf)
  end
with is_pforest_induction_rec (s1 : pforest A) (H : is_pforest A PA s1) {struct H} : P0 s1 :=
  match H in is_pforest _ _ s2 return P0 s2 with
  | is_pempty _ _ => His_pempty
  | is_pcons _ _ t Pt f Pf =>
      His_pcons t Pt (is_ptree_induction_rec t Pt) f Pf (is_pforest_induction_rec f Pf)
  end
for
is_ptree_induction_rec.
  Definition pforest_induction : forall (A : Type) (PA : A -> Type)
         (P : ptree A -> Type) (P0 : pforest A -> Type),
       (forall (x : A), PA x -> forall f : pforest A,
        is_pforest A PA f -> P0 f -> P (pnode A x f)) ->
       P0 (pempty A) ->
       (forall t : ptree A, is_ptree A PA t -> P t -> forall f : pforest A,
        is_pforest A PA f -> P0 f -> P0 (pcons A t f)) ->
       forall s1 : pforest A, is_pforest A PA s1 -> P0 s1 :=
fun (A : Type) (PA : A -> Type) (P : ptree A -> Type) (P0 : pforest A -> Type)
  (His_pnode : forall x : A, PA x -> forall f : pforest A, is_pforest A PA f -> P0 f -> P (pnode A x f))
  (His_pempty : P0 (pempty A))
  (His_pcons : forall t : ptree A,
               is_ptree A PA t -> P t -> forall f : pforest A, is_pforest A PA f -> P0 f -> P0 (pcons A t f)) =>
fix is_ptree_induction_rec (s1 : ptree A) (H : is_ptree A PA s1) {struct H} : P s1 :=
  match H in is_ptree _ _ s2 return P s2 with
  | is_pnode _ _ x Px f Pf => His_pnode x Px f Pf (is_pforest_induction_rec f Pf)
  end
with is_pforest_induction_rec (s1 : pforest A) (H : is_pforest A PA s1) {struct H} : P0 s1 :=
  match H in is_pforest _ _ s2 return P0 s2 with
  | is_pempty _ _ => His_pempty
  | is_pcons _ _ t Pt f Pf =>
      His_pcons t Pt (is_ptree_induction_rec t Pt) f Pf (is_pforest_induction_rec f Pf)
  end
for
is_pforest_induction_rec.
End ParametrizedMutualInductionExpected.

Module Type ParametrizedMutualParam2Expected.
  Include ParametrizedMutualBase.
  Universe ptree_R_arg_u ptree_R_u0 ptree_R_u1.
  Inductive ptree_R (A1 A2 : Type@{ptree_R_arg_u}) (A_R : A1 -> A2 -> Type@{ptree_R_arg_u}) : ptree A1 -> ptree A2 -> Type@{ptree_R_u0} :=
  | pnode_R : forall (x1 : A1) (x2 : A2),
      A_R x1 x2 -> forall (f1 : pforest A1) (f2 : pforest A2),
      pforest_R f1 f2 ->
      ptree_R (@pnode A1 x1 f1) (@pnode A2 x2 f2)
  with pforest_R (A1 A2 : Type@{ptree_R_arg_u}) (A_R : A1 -> A2 -> Type@{ptree_R_arg_u}) : pforest A1 -> pforest A2 -> Type@{ptree_R_u1} :=
  | pempty_R : pforest_R (@pempty A1) (@pempty A2)
  | pcons_R : forall (t1 : ptree A1) (t2 : ptree A2),
      ptree_R t1 t2 -> forall (f1 : pforest A1) (f2 : pforest A2),
      pforest_R f1 f2 ->
      pforest_R (@pcons A1 t1 f1) (@pcons A2 t2 f2).
  Definition param_ptree_R : param2.param_db ptree
         ptree ptree_R :=
  @param2.store_param _ _ _ ptree ptree ptree_R.
  Definition param_pforest_R : param2.param_db pforest
         pforest pforest_R :=
  @param2.store_param _ _ _ pforest pforest pforest_R.
  Definition param_pnode_R : param2.param_db pnode
         pnode pnode_R :=
  @param2.store_param _ _ _ pnode pnode pnode_R.
  Definition param_pempty_R : param2.param_db pempty
         pempty pempty_R :=
  @param2.store_param _ _ _ pempty pempty pempty_R.
  Definition param_pcons_R : param2.param_db pcons
         pcons pcons_R :=
  @param2.store_param _ _ _ pcons pcons pcons_R.
End ParametrizedMutualParam2Expected.

Module Type ParametrizedMutualTagExpected.
  Include ParametrizedMutualBase.
  Definition ptree_tag : forall A : Type, ptree A -> BinNums.positive :=
  fun (A : Type) (i : ptree A) =>
  match i with
  | pnode _ _ _ => BinNums.xH
  end.
  Definition pforest_tag : forall A : Type, pforest A -> BinNums.positive :=
  fun (A : Type) (i : pforest A) =>
  match i with
  | pempty _ => BinNums.xH
  | pcons _ _ _ => BinNums.xO BinNums.xH
  end.
End ParametrizedMutualTagExpected.

Module Type ParametrizedMutualFieldsExpected.
  Include ParametrizedMutualTagExpected.
  Universe box_ptree_pnode_u box_pforest_pempty_u box_pforest_pcons_u.
  Constraint Set < box_ptree_pnode_u.
  Constraint Set < box_pforest_pempty_u.
  Constraint Set < box_pforest_pcons_u.
  Record box_ptree_pnode (A : Type) : Type@{box_ptree_pnode_u} := Box_ptree_pnode {
    Box_ptree_pnode_0 : A;
    Box_ptree_pnode_1 : pforest A;
  }.
  Record box_pforest_pempty (A : Type) : Type@{box_pforest_pempty_u} := Box_pforest_pempty {}.
  Record box_pforest_pcons (A : Type) : Type@{box_pforest_pcons_u} := Box_pforest_pcons {
    Box_pforest_pcons_0 : ptree A;
    Box_pforest_pcons_1 : pforest A;
  }.
  Definition ptree_fields_t : Type -> BinNums.positive -> Type :=
  fun (p : Type) (_ : BinNums.positive) =>
  box_ptree_pnode p.
  Definition ptree_fields : forall (p : Type) (i : ptree p),
       ptree_fields_t p
         (ptree_tag p i) :=
  fun (p : Type) (i : ptree p) =>
  match
    i as i0
    return
      ptree_fields_t p
        (ptree_tag p i0)
  with
  | pnode _ x f =>
      {|
        Box_ptree_pnode_0 := x;
        Box_ptree_pnode_1 := f
      |}
  end.
  Definition ptree_construct : forall p : Type,
       BinNums.positive ->
       box_ptree_pnode p ->
       option (ptree p) :=
  fun (p : Type) (_ : BinNums.positive)
    (b : box_ptree_pnode p) =>
  match b with
  | {|
      Box_ptree_pnode_0 := Box_ptree_pnode_0;
      Box_ptree_pnode_1 := Box_ptree_pnode_1
    |} =>
      Some
        (pnode p Box_ptree_pnode_0 Box_ptree_pnode_1)
  end.
  Parameter ptree_constructP : forall (A : Type) (i : ptree A),
       ptree_construct A
         (ptree_tag A i)
         (ptree_fields A i) =
       Some i.
  Definition pforest_fields_t : Type -> BinNums.positive -> Type :=
  fun (p : Type) (p0 : BinNums.positive) =>
  match p0 with
  | BinNums.xI _ => unit
  | BinNums.xO _ => box_pforest_pcons p
  | BinNums.xH => box_pforest_pempty p
  end.
  Definition pforest_fields : forall (p : Type) (i : pforest p),
       pforest_fields_t p
         (pforest_tag p i) :=
  fun (p : Type) (i : pforest p) =>
  match
    i as i0
    return
      pforest_fields_t p
        (pforest_tag p i0)
  with
  | pempty _ => Box_pforest_pempty p
  | pcons _ t f =>
      {|
        Box_pforest_pcons_0 := t;
        Box_pforest_pcons_1 := f
      |}
  end.
  Definition pforest_construct : forall (p : Type) (p0 : BinNums.positive),
       pforest_fields_t p p0 ->
       option (pforest p) :=
  fun (p : Type) (p0 : BinNums.positive) =>
  match
    p0 as i
    return
      pforest_fields_t p i ->
      option (pforest p)
  with
  | BinNums.xI _ => fun _ : unit => None
  | BinNums.xO _ =>
      fun b : box_pforest_pcons p =>
      match b with
      | {|
          Box_pforest_pcons_0 := Box_pforest_pcons_0;
          Box_pforest_pcons_1 := Box_pforest_pcons_1
        |} =>
          Some
            (pcons p Box_pforest_pcons_0
               Box_pforest_pcons_1)
      end
  | BinNums.xH =>
      fun _ : box_pforest_pempty p =>
      Some (pempty p)
  end.
  Parameter pforest_constructP : forall (A : Type) (i : pforest A),
       pforest_construct A
         (pforest_tag A i)
         (pforest_fields A i) =
       Some i.
End ParametrizedMutualFieldsExpected.

Module Type ParametrizedMutualEqbExpected.
  Include ParametrizedMutualFieldsExpected.
  Definition ptree_eqb : forall a : Type,
       (a -> a -> bool) ->
       ptree a -> ptree a -> bool :=
  fun (a : Type) (eqA : a -> a -> bool) =>
  fix ptree (x1 x2 : ptree a) {struct x1} : bool :=
    match x1 with
    | pnode _ x f =>
        eqb_core_defs.eqb_body (tagB:=ptree_tag a)
          (fields_tA:=fun _ : BinNums.positive =>
                      box_ptree_pnode a)
          (fields_tB:=ptree_fields_t a)
          (ptree_fields a)
          (fun (_ : BinNums.positive)
             (a0 b : box_ptree_pnode a) =>
           match a0 with
           | {|
               Box_ptree_pnode_0 := Box_ptree_pnode_0;
               Box_ptree_pnode_1 := Box_ptree_pnode_1
             |} =>
               match b with
               | {|
                   Box_ptree_pnode_0 := Box_ptree_pnode_2;
                   Box_ptree_pnode_1 := Box_ptree_pnode_3
                 |} =>
                   (eqA Box_ptree_pnode_0 Box_ptree_pnode_2 &&
                    (pforest Box_ptree_pnode_1 Box_ptree_pnode_3 && true))%bool
               end
           end)
          (t1:=ptree_tag a
                 (pnode a x f))
          {|
            Box_ptree_pnode_0 := x;
            Box_ptree_pnode_1 := f
          |} x2
    end
  with pforest (x1 x2 : pforest a) {struct x1} : bool :=
    match x1 with
    | pempty _ =>
        eqb_core_defs.eqb_body (tagB:=pforest_tag a)
          (fields_tA:=pforest_fields_t a)
          (fields_tB:=pforest_fields_t a)
          (pforest_fields a)
          (fun x : BinNums.positive =>
           match
             x as i
             return
               pforest_fields_t a i ->
               pforest_fields_t a i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b : box_pforest_pcons a =>
               match a0 with
               | {|
                   Box_pforest_pcons_0 :=
                     Box_pforest_pcons_0;
                   Box_pforest_pcons_1 :=
                     Box_pforest_pcons_1
                 |} =>
                   match b with
                   | {|
                       Box_pforest_pcons_0 :=
                         Box_pforest_pcons_2;
                       Box_pforest_pcons_1 :=
                         Box_pforest_pcons_3
                     |} =>
                       (ptree Box_pforest_pcons_0 Box_pforest_pcons_2 &&
                        (pforest Box_pforest_pcons_1 Box_pforest_pcons_3 &&
                         true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_pforest_pempty a => true
           end)
          (t1:=pforest_tag a
                 (pempty a))
          (Box_pforest_pempty a) x2
    | pcons _ t f =>
        eqb_core_defs.eqb_body (tagB:=pforest_tag a)
          (fields_tA:=pforest_fields_t a)
          (fields_tB:=pforest_fields_t a)
          (pforest_fields a)
          (fun x : BinNums.positive =>
           match
             x as i
             return
               pforest_fields_t a i ->
               pforest_fields_t a i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b : box_pforest_pcons a =>
               match a0 with
               | {|
                   Box_pforest_pcons_0 :=
                     Box_pforest_pcons_0;
                   Box_pforest_pcons_1 :=
                     Box_pforest_pcons_1
                 |} =>
                   match b with
                   | {|
                       Box_pforest_pcons_0 :=
                         Box_pforest_pcons_2;
                       Box_pforest_pcons_1 :=
                         Box_pforest_pcons_3
                     |} =>
                       (ptree Box_pforest_pcons_0 Box_pforest_pcons_2 &&
                        (pforest Box_pforest_pcons_1 Box_pforest_pcons_3 &&
                         true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_pforest_pempty a => true
           end)
          (t1:=pforest_tag a
                 (pcons a t f))
          {|
            Box_pforest_pcons_0 := t;
            Box_pforest_pcons_1 := f
          |} x2
    end
  for
  ptree.
  Definition pforest_eqb : forall a : Type,
       (a -> a -> bool) ->
       pforest a ->
       pforest a -> bool :=
  fun (a : Type) (eqA : a -> a -> bool) =>
  fix ptree (x1 x2 : ptree a) {struct x1} : bool :=
    match x1 with
    | pnode _ x f =>
        eqb_core_defs.eqb_body (tagB:=ptree_tag a)
          (fields_tA:=fun _ : BinNums.positive =>
                      box_ptree_pnode a)
          (fields_tB:=ptree_fields_t a)
          (ptree_fields a)
          (fun (_ : BinNums.positive)
             (a0 b : box_ptree_pnode a) =>
           match a0 with
           | {|
               Box_ptree_pnode_0 := Box_ptree_pnode_0;
               Box_ptree_pnode_1 := Box_ptree_pnode_1
             |} =>
               match b with
               | {|
                   Box_ptree_pnode_0 := Box_ptree_pnode_2;
                   Box_ptree_pnode_1 := Box_ptree_pnode_3
                 |} =>
                   (eqA Box_ptree_pnode_0 Box_ptree_pnode_2 &&
                    (pforest Box_ptree_pnode_1 Box_ptree_pnode_3 && true))%bool
               end
           end)
          (t1:=ptree_tag a
                 (pnode a x f))
          {|
            Box_ptree_pnode_0 := x;
            Box_ptree_pnode_1 := f
          |} x2
    end
  with pforest (x1 x2 : pforest a) {struct x1} : bool :=
    match x1 with
    | pempty _ =>
        eqb_core_defs.eqb_body (tagB:=pforest_tag a)
          (fields_tA:=pforest_fields_t a)
          (fields_tB:=pforest_fields_t a)
          (pforest_fields a)
          (fun x : BinNums.positive =>
           match
             x as i
             return
               pforest_fields_t a i ->
               pforest_fields_t a i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b : box_pforest_pcons a =>
               match a0 with
               | {|
                   Box_pforest_pcons_0 :=
                     Box_pforest_pcons_0;
                   Box_pforest_pcons_1 :=
                     Box_pforest_pcons_1
                 |} =>
                   match b with
                   | {|
                       Box_pforest_pcons_0 :=
                         Box_pforest_pcons_2;
                       Box_pforest_pcons_1 :=
                         Box_pforest_pcons_3
                     |} =>
                       (ptree Box_pforest_pcons_0 Box_pforest_pcons_2 &&
                        (pforest Box_pforest_pcons_1 Box_pforest_pcons_3 &&
                         true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_pforest_pempty a => true
           end)
          (t1:=pforest_tag a
                 (pempty a))
          (Box_pforest_pempty a) x2
    | pcons _ t f =>
        eqb_core_defs.eqb_body (tagB:=pforest_tag a)
          (fields_tA:=pforest_fields_t a)
          (fields_tB:=pforest_fields_t a)
          (pforest_fields a)
          (fun x : BinNums.positive =>
           match
             x as i
             return
               pforest_fields_t a i ->
               pforest_fields_t a i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b : box_pforest_pcons a =>
               match a0 with
               | {|
                   Box_pforest_pcons_0 :=
                     Box_pforest_pcons_0;
                   Box_pforest_pcons_1 :=
                     Box_pforest_pcons_1
                 |} =>
                   match b with
                   | {|
                       Box_pforest_pcons_0 :=
                         Box_pforest_pcons_2;
                       Box_pforest_pcons_1 :=
                         Box_pforest_pcons_3
                     |} =>
                       (ptree Box_pforest_pcons_0 Box_pforest_pcons_2 &&
                        (pforest Box_pforest_pcons_1 Box_pforest_pcons_3 &&
                         true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_pforest_pempty a => true
           end)
          (t1:=pforest_tag a
                 (pcons a t f))
          {|
            Box_pforest_pcons_0 := t;
            Box_pforest_pcons_1 := f
          |} x2
    end
  for
  pforest.
  Definition ptree_eqb_fields : forall p : Type,
       (p -> p -> bool) ->
       (ptree p ->
        ptree p -> bool) ->
       BinNums.positive ->
       box_ptree_pnode p ->
       box_ptree_pnode p -> bool :=
  fun (p : Type) (eqp : p -> p -> bool)
    (_ : ptree p -> ptree p -> bool)
    (_ : BinNums.positive) (a b : box_ptree_pnode p) =>
  match a with
  | {|
      Box_ptree_pnode_0 := Box_ptree_pnode_0;
      Box_ptree_pnode_1 := Box_ptree_pnode_1
    |} =>
      match b with
      | {|
          Box_ptree_pnode_0 := Box_ptree_pnode_2;
          Box_ptree_pnode_1 := Box_ptree_pnode_3
        |} =>
          (eqp Box_ptree_pnode_0 Box_ptree_pnode_2 &&
           (pforest_eqb p eqp Box_ptree_pnode_1
              Box_ptree_pnode_3 &&
            true))%bool
      end
  end.
  Definition pforest_eqb_fields : forall p : Type,
       (p -> p -> bool) ->
       (pforest p ->
        pforest p -> bool) ->
       forall x : BinNums.positive,
       pforest_fields_t p x ->
       pforest_fields_t p x -> bool :=
  fun (p : Type) (eqp : p -> p -> bool)
    (rec : pforest p ->
           pforest p -> bool)
    (x : BinNums.positive) =>
  match
    x as i
    return
      pforest_fields_t p i ->
      pforest_fields_t p i -> bool
  with
  | BinNums.xI _ => fun _ _ : unit => true
  | BinNums.xO _ =>
      fun a b : box_pforest_pcons p =>
      match a with
      | {|
          Box_pforest_pcons_0 := Box_pforest_pcons_0;
          Box_pforest_pcons_1 := Box_pforest_pcons_1
        |} =>
          match b with
          | {|
              Box_pforest_pcons_0 := Box_pforest_pcons_2;
              Box_pforest_pcons_1 := Box_pforest_pcons_3
            |} =>
              (ptree_eqb p eqp Box_pforest_pcons_0
                 Box_pforest_pcons_2 &&
               (rec Box_pforest_pcons_1 Box_pforest_pcons_3 && true))%bool
          end
      end
  | BinNums.xH => fun _ _ : box_pforest_pempty p => true
  end.
End ParametrizedMutualEqbExpected.

Module Type ParametrizedMutualEqbCorrectExpected.
  Include ParametrizedMutualEqbExpected.
  Parameter ptree_eqb_correct : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_correct eqA ->
       forall x : ptree A, eqb_core_defs.eqb_correct_on (ptree_eqb A eqA) x.
  Parameter pforest_eqb_correct : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_correct eqA ->
       forall x : pforest A, eqb_core_defs.eqb_correct_on (pforest_eqb A eqA) x.
  Parameter ptree_eqb_refl : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_reflexive eqA ->
       forall x : ptree A, eqb_core_defs.eqb_refl_on (ptree_eqb A eqA) x.
  Parameter pforest_eqb_refl : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_reflexive eqA ->
       forall x : pforest A, eqb_core_defs.eqb_refl_on (pforest_eqb A eqA) x.
End ParametrizedMutualEqbCorrectExpected.

Module Type ParametrizedMutualEqbOKExpected.
  Include ParametrizedMutualEqbCorrectExpected.
  Parameter ptree_eqb_OK : forall (A : Type) (eqA : A -> A -> bool),
       (forall x y : A, reflect (x = y) (eqA x y)) ->
       forall x y : ptree A, reflect (x = y) (ptree_eqb A eqA x y).
  Parameter pforest_eqb_OK : forall (A : Type) (eqA : A -> A -> bool),
       (forall x y : A, reflect (x = y) (eqA x y)) ->
       forall x y : pforest A, reflect (x = y) (pforest_eqb A eqA x y).
  Parameter ptree_eqb_OK_sumbool : forall A : Type,
       (forall x y : A, {x = y} + {x <> y}) ->
       forall x y : ptree A, {x = y} + {x <> y}.
  Parameter pforest_eqb_OK_sumbool : forall A : Type,
       (forall x y : A, {x = y} + {x <> y}) ->
       forall x y : pforest A, {x = y} + {x <> y}.
End ParametrizedMutualEqbOKExpected.

Module Type ParametrizedMutualIsKExpected.
  Include ParametrizedMutualBase.
  Definition ptree_is_pnode : forall A : Type, ptree A -> bool :=
  fun (A : Type) (i : ptree A) =>
  match i with
  | pnode _ _ _ => true
  end.
  Definition pforest_is_pempty : forall A : Type, pforest A -> bool :=
  fun (A : Type) (i : pforest A) =>
  match i with
  | pempty _ => true
  | pcons _ _ _ => false
  end.
  Definition pforest_is_pcons : forall A : Type, pforest A -> bool :=
  fun (A : Type) (i : pforest A) =>
  match i with
  | pempty _ => false
  | pcons _ _ _ => true
  end.
End ParametrizedMutualIsKExpected.

Module Type ParametrizedMutualProjKExpected.
  Include ParametrizedMutualBase.
  Definition ptree_projpnode1 : forall A : Type,
       A ->
       pforest A ->
       ptree A -> A :=
  fun (A : Type) (_ : A) (_ : pforest A)
    (i : ptree A) =>
  match i with
  | pnode _ x0 _ => x0
  end.
  Definition ptree_projpnode2 : forall A : Type,
       A ->
       pforest A ->
       ptree A -> pforest A :=
  fun (A : Type) (_ : A) (_ : pforest A)
    (i : ptree A) =>
  match i with
  | pnode _ _ f0 => f0
  end.
  Definition pforest_projpcons1 : forall A : Type,
       ptree A ->
       pforest A ->
       pforest A -> ptree A :=
  fun (A : Type) (t : ptree A)
    (_ i : pforest A) =>
  match i with
  | pempty _ => t
  | pcons _ t0 _ => t0
  end.
  Definition pforest_projpcons2 : forall A : Type,
       ptree A ->
       pforest A ->
       pforest A -> pforest A :=
  fun (A : Type) (_ : ptree A)
    (f i : pforest A) =>
  match i with
  | pempty _ => f
  | pcons _ _ f0 => f0
  end.
End ParametrizedMutualProjKExpected.

Module Type ParametrizedMutualBcongrExpected.
  Include ParametrizedMutualProjKExpected.
  Parameter ptree_bcongr_pnode : forall (A : Type) (x y : A) (b : bool),
       reflect (x = y) b ->
       forall (x0 y0 : pforest A) (b0 : bool),
       reflect (x0 = y0) b0 ->
       reflect
         (pnode A x x0 =
          pnode A y y0)
         (b && b0).
  Parameter pforest_bcongr_pempty : forall A : Type,
       reflect
         (pempty A =
          pempty A)
         true.
  Parameter pforest_bcongr_pcons : forall (A : Type) (x y : ptree A) (b : bool),
       reflect (x = y) b ->
       forall (x0 y0 : pforest A) (b0 : bool),
       reflect (x0 = y0) b0 ->
       reflect
         (pcons A x x0 =
          pcons A y y0)
         (b && b0).
End ParametrizedMutualBcongrExpected.

Module Type TripleMutualBase.
  Include test_derive_corelib.Mutual.Triple.
End TripleMutualBase.

Module Type TripleMutualMapExpected.
  Include TripleMutualBase.
  Definition alpha_map : alpha -> alpha :=
  fix alpha_map_rec (x : alpha) : alpha :=
    match x with
    | alpha0 => alpha0
    | alpha1 b => alpha1 (beta_map_rec b)
    end
  with beta_map_rec (x : beta) : beta :=
    match x with
    | beta0 => beta0
    | beta1 g => beta1 (gamma_map_rec g)
    end
  with gamma_map_rec (x : gamma) : gamma :=
    match x with
    | gamma0 => gamma0
    | gamma1 a b => gamma1 (alpha_map_rec a) (beta_map_rec b)
    end
  for
  alpha_map_rec.
  Definition beta_map : beta -> beta :=
  fix alpha_map_rec (x : alpha) : alpha :=
    match x with
    | alpha0 => alpha0
    | alpha1 b => alpha1 (beta_map_rec b)
    end
  with beta_map_rec (x : beta) : beta :=
    match x with
    | beta0 => beta0
    | beta1 g => beta1 (gamma_map_rec g)
    end
  with gamma_map_rec (x : gamma) : gamma :=
    match x with
    | gamma0 => gamma0
    | gamma1 a b => gamma1 (alpha_map_rec a) (beta_map_rec b)
    end
  for
  beta_map_rec.
  Definition gamma_map : gamma -> gamma :=
  fix alpha_map_rec (x : alpha) : alpha :=
    match x with
    | alpha0 => alpha0
    | alpha1 b => alpha1 (beta_map_rec b)
    end
  with beta_map_rec (x : beta) : beta :=
    match x with
    | beta0 => beta0
    | beta1 g => beta1 (gamma_map_rec g)
    end
  with gamma_map_rec (x : gamma) : gamma :=
    match x with
    | gamma0 => gamma0
    | gamma1 a b => gamma1 (alpha_map_rec a) (beta_map_rec b)
    end
  for
  gamma_map_rec.
End TripleMutualMapExpected.

Module Type TripleMutualEqbExpected.
  Include TripleMutualBase.
  Universe box_alpha_alpha0_u box_alpha_alpha1_u box_beta_beta0_u box_beta_beta1_u box_gamma_gamma0_u box_gamma_gamma1_u.
  Constraint Set < box_alpha_alpha0_u.
  Constraint Set < box_alpha_alpha1_u.
  Constraint Set < box_beta_beta0_u.
  Constraint Set < box_beta_beta1_u.
  Constraint Set < box_gamma_gamma0_u.
  Constraint Set < box_gamma_gamma1_u.
  Record box_alpha_alpha0 : Type@{box_alpha_alpha0_u} := Box_alpha_alpha0 {}.
  Record box_alpha_alpha1 : Type@{box_alpha_alpha1_u} := Box_alpha_alpha1 {
    Box_alpha_alpha1_0 : beta;
  }.
  Record box_beta_beta0 : Type@{box_beta_beta0_u} := Box_beta_beta0 {}.
  Record box_beta_beta1 : Type@{box_beta_beta1_u} := Box_beta_beta1 {
    Box_beta_beta1_0 : gamma;
  }.
  Record box_gamma_gamma0 : Type@{box_gamma_gamma0_u} := Box_gamma_gamma0 {}.
  Record box_gamma_gamma1 : Type@{box_gamma_gamma1_u} := Box_gamma_gamma1 {
    Box_gamma_gamma1_0 : alpha;
    Box_gamma_gamma1_1 : beta;
  }.
  Definition alpha_tag : alpha -> BinNums.positive :=
  fun i : alpha =>
  match i with
  | alpha0 => BinNums.xH
  | alpha1 _ => BinNums.xO BinNums.xH
  end.
  Definition beta_tag : beta -> BinNums.positive :=
  fun i : beta =>
  match i with
  | beta0 => BinNums.xH
  | beta1 _ => BinNums.xO BinNums.xH
  end.
  Definition gamma_tag : gamma -> BinNums.positive :=
  fun i : gamma =>
  match i with
  | gamma0 => BinNums.xH
  | gamma1 _ _ => BinNums.xO BinNums.xH
  end.
  Definition alpha_fields_t : BinNums.positive -> Type :=
  fun p : BinNums.positive =>
  match p with
  | BinNums.xI _ => unit
  | BinNums.xO _ => box_alpha_alpha1
  | BinNums.xH => box_alpha_alpha0
  end.
  Definition beta_fields_t : BinNums.positive -> Type :=
  fun p : BinNums.positive =>
  match p with
  | BinNums.xI _ => unit
  | BinNums.xO _ => box_beta_beta1
  | BinNums.xH => box_beta_beta0
  end.
  Definition gamma_fields_t : BinNums.positive -> Type :=
  fun p : BinNums.positive =>
  match p with
  | BinNums.xI _ => unit
  | BinNums.xO _ => box_gamma_gamma1
  | BinNums.xH => box_gamma_gamma0
  end.
  Definition alpha_fields : forall i : alpha,
       alpha_fields_t
         (alpha_tag i) :=
  fun i : alpha =>
  match
    i as i0
    return
      alpha_fields_t
        (alpha_tag i0)
  with
  | alpha0 =>
      Box_alpha_alpha0
  | alpha1 b =>
      {| Box_alpha_alpha1_0 := b |}
  end.
  Definition beta_fields : forall i : beta,
       beta_fields_t
         (beta_tag i) :=
  fun i : beta =>
  match
    i as i0
    return
      beta_fields_t
        (beta_tag i0)
  with
  | beta0 => Box_beta_beta0
  | beta1 g =>
      {| Box_beta_beta1_0 := g |}
  end.
  Definition gamma_fields : forall i : gamma,
       gamma_fields_t
         (gamma_tag i) :=
  fun i : gamma =>
  match
    i as i0
    return
      gamma_fields_t
        (gamma_tag i0)
  with
  | gamma0 =>
      Box_gamma_gamma0
  | gamma1 a b =>
      {|
        Box_gamma_gamma1_0 := a;
        Box_gamma_gamma1_1 := b
      |}
  end.
  Definition alpha_construct : forall p : BinNums.positive,
       alpha_fields_t p ->
       option alpha :=
  fun p : BinNums.positive =>
  match
    p as i
    return
      alpha_fields_t i ->
      option alpha
  with
  | BinNums.xI _ => fun _ : unit => None
  | BinNums.xO _ =>
      fun b : box_alpha_alpha1 =>
      match b with
      | {| Box_alpha_alpha1_0 := Box_alpha_alpha1_0 |} =>
          Some (alpha1 Box_alpha_alpha1_0)
      end
  | BinNums.xH =>
      fun _ : box_alpha_alpha0 =>
      Some alpha0
  end.
  Definition beta_construct : forall p : BinNums.positive,
       beta_fields_t p ->
       option beta :=
  fun p : BinNums.positive =>
  match
    p as i
    return
      beta_fields_t i ->
      option beta
  with
  | BinNums.xI _ => fun _ : unit => None
  | BinNums.xO _ =>
      fun b : box_beta_beta1 =>
      match b with
      | {| Box_beta_beta1_0 := Box_beta_beta1_0 |} =>
          Some (beta1 Box_beta_beta1_0)
      end
  | BinNums.xH =>
      fun _ : box_beta_beta0 =>
      Some beta0
  end.
  Definition gamma_construct : forall p : BinNums.positive,
       gamma_fields_t p ->
       option gamma :=
  fun p : BinNums.positive =>
  match
    p as i
    return
      gamma_fields_t i ->
      option gamma
  with
  | BinNums.xI _ => fun _ : unit => None
  | BinNums.xO _ =>
      fun b : box_gamma_gamma1 =>
      match b with
      | {|
          Box_gamma_gamma1_0 := Box_gamma_gamma1_0;
          Box_gamma_gamma1_1 := Box_gamma_gamma1_1
        |} =>
          Some
            (gamma1 Box_gamma_gamma1_0
               Box_gamma_gamma1_1)
      end
  | BinNums.xH =>
      fun _ : box_gamma_gamma0 =>
      Some gamma0
  end.
  Parameter alpha_constructP : forall i : alpha,
       alpha_construct
         (alpha_tag i)
         (alpha_fields i) =
       Some i.
  Parameter beta_constructP : forall i : beta,
       beta_construct
         (beta_tag i)
         (beta_fields i) =
       Some i.
  Parameter gamma_constructP : forall i : gamma,
       gamma_construct
         (gamma_tag i)
         (gamma_fields i) =
       Some i.
  Definition alpha_eqb : alpha -> alpha -> bool :=
  fix alpha (x1 x2 : alpha) {struct x1} : bool :=
    match x1 with
    | alpha0 =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 alpha0)
          Box_alpha_alpha0 x2
    | alpha1 b =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b0 : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b0 with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 (alpha1 b))
          {| Box_alpha_alpha1_0 := b |} x2
    end
  with beta (x1 x2 : beta) {struct x1} : bool :=
    match x1 with
    | beta0 =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag beta0)
          Box_beta_beta0 x2
    | beta1 g =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag
                 (beta1 g))
          {| Box_beta_beta1_0 := g |} x2
    end
  with gamma (x1 x2 : gamma) {struct x1} : bool :=
    match x1 with
    | gamma0 =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_gamma_gamma1 =>
               match a with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 gamma0)
          Box_gamma_gamma0 x2
    | gamma1 a b =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b0 : box_gamma_gamma1 =>
               match a0 with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b0 with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 (gamma1 a b))
          {|
            Box_gamma_gamma1_0 := a;
            Box_gamma_gamma1_1 := b
          |} x2
    end
  for
  alpha.
  Definition beta_eqb : beta -> beta -> bool :=
  fix alpha (x1 x2 : alpha) {struct x1} : bool :=
    match x1 with
    | alpha0 =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 alpha0)
          Box_alpha_alpha0 x2
    | alpha1 b =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b0 : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b0 with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 (alpha1 b))
          {| Box_alpha_alpha1_0 := b |} x2
    end
  with beta (x1 x2 : beta) {struct x1} : bool :=
    match x1 with
    | beta0 =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag beta0)
          Box_beta_beta0 x2
    | beta1 g =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag
                 (beta1 g))
          {| Box_beta_beta1_0 := g |} x2
    end
  with gamma (x1 x2 : gamma) {struct x1} : bool :=
    match x1 with
    | gamma0 =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_gamma_gamma1 =>
               match a with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 gamma0)
          Box_gamma_gamma0 x2
    | gamma1 a b =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b0 : box_gamma_gamma1 =>
               match a0 with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b0 with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 (gamma1 a b))
          {|
            Box_gamma_gamma1_0 := a;
            Box_gamma_gamma1_1 := b
          |} x2
    end
  for
  beta.
  Definition gamma_eqb : gamma ->
       gamma -> bool :=
  fix alpha (x1 x2 : alpha) {struct x1} : bool :=
    match x1 with
    | alpha0 =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 alpha0)
          Box_alpha_alpha0 x2
    | alpha1 b =>
        eqb_core_defs.eqb_body (tagB:=alpha_tag)
          (fields_tA:=alpha_fields_t)
          (fields_tB:=alpha_fields_t)
          alpha_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               alpha_fields_t i ->
               alpha_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b0 : box_alpha_alpha1 =>
               match a with
               | {|
                   Box_alpha_alpha1_0 :=
                     Box_alpha_alpha1_0
                 |} =>
                   match b0 with
                   | {|
                       Box_alpha_alpha1_0 :=
                         Box_alpha_alpha1_1
                     |} =>
                       (beta Box_alpha_alpha1_0 Box_alpha_alpha1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_alpha_alpha0 => true
           end)
          (t1:=alpha_tag
                 (alpha1 b))
          {| Box_alpha_alpha1_0 := b |} x2
    end
  with beta (x1 x2 : beta) {struct x1} : bool :=
    match x1 with
    | beta0 =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag beta0)
          Box_beta_beta0 x2
    | beta1 g =>
        eqb_core_defs.eqb_body (tagB:=beta_tag)
          (fields_tA:=beta_fields_t)
          (fields_tB:=beta_fields_t)
          beta_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               beta_fields_t i ->
               beta_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_beta_beta1 =>
               match a with
               | {|
                   Box_beta_beta1_0 :=
                     Box_beta_beta1_0
                 |} =>
                   match b with
                   | {|
                       Box_beta_beta1_0 :=
                         Box_beta_beta1_1
                     |} =>
                       (gamma Box_beta_beta1_0 Box_beta_beta1_1 && true)%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_beta_beta0 => true
           end)
          (t1:=beta_tag
                 (beta1 g))
          {| Box_beta_beta1_0 := g |} x2
    end
  with gamma (x1 x2 : gamma) {struct x1} : bool :=
    match x1 with
    | gamma0 =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a b : box_gamma_gamma1 =>
               match a with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 gamma0)
          Box_gamma_gamma0 x2
    | gamma1 a b =>
        eqb_core_defs.eqb_body (tagB:=gamma_tag)
          (fields_tA:=gamma_fields_t)
          (fields_tB:=gamma_fields_t)
          gamma_fields
          (fun x : BinNums.positive =>
           match
             x as i
             return
               gamma_fields_t i ->
               gamma_fields_t i -> bool
           with
           | BinNums.xI _ => fun _ _ : unit => true
           | BinNums.xO _ =>
               fun a0 b0 : box_gamma_gamma1 =>
               match a0 with
               | {|
                   Box_gamma_gamma1_0 :=
                     Box_gamma_gamma1_0;
                   Box_gamma_gamma1_1 :=
                     Box_gamma_gamma1_1
                 |} =>
                   match b0 with
                   | {|
                       Box_gamma_gamma1_0 :=
                         Box_gamma_gamma1_2;
                       Box_gamma_gamma1_1 :=
                         Box_gamma_gamma1_3
                     |} =>
                       (alpha Box_gamma_gamma1_0 Box_gamma_gamma1_2 &&
                        (beta Box_gamma_gamma1_1 Box_gamma_gamma1_3 && true))%bool
                   end
               end
           | BinNums.xH =>
               fun _ _ : box_gamma_gamma0 => true
           end)
          (t1:=gamma_tag
                 (gamma1 a b))
          {|
            Box_gamma_gamma1_0 := a;
            Box_gamma_gamma1_1 := b
          |} x2
    end
  for
  gamma.
  Definition alpha_eqb_fields : (alpha ->
        alpha -> bool) ->
       forall x : BinNums.positive,
       alpha_fields_t x ->
       alpha_fields_t x -> bool :=
  fun
    (_ : alpha ->
         alpha -> bool)
    (x : BinNums.positive) =>
  match
    x as i
    return
      alpha_fields_t i ->
      alpha_fields_t i -> bool
  with
  | BinNums.xI _ => fun _ _ : unit => true
  | BinNums.xO _ =>
      fun a b : box_alpha_alpha1 =>
      match a with
      | {| Box_alpha_alpha1_0 := Box_alpha_alpha1_0 |} =>
          match b with
          | {|
              Box_alpha_alpha1_0 := Box_alpha_alpha1_1
            |} =>
              (beta_eqb Box_alpha_alpha1_0
                 Box_alpha_alpha1_1 &&
               true)%bool
          end
      end
  | BinNums.xH => fun _ _ : box_alpha_alpha0 => true
  end.
  Definition beta_eqb_fields : (beta ->
        beta -> bool) ->
       forall x : BinNums.positive,
       beta_fields_t x ->
       beta_fields_t x -> bool :=
  fun
    (_ : beta -> beta -> bool)
    (x : BinNums.positive) =>
  match
    x as i
    return
      beta_fields_t i ->
      beta_fields_t i -> bool
  with
  | BinNums.xI _ => fun _ _ : unit => true
  | BinNums.xO _ =>
      fun a b : box_beta_beta1 =>
      match a with
      | {| Box_beta_beta1_0 := Box_beta_beta1_0 |} =>
          match b with
          | {| Box_beta_beta1_0 := Box_beta_beta1_1 |} =>
              (gamma_eqb Box_beta_beta1_0
                 Box_beta_beta1_1 &&
               true)%bool
          end
      end
  | BinNums.xH => fun _ _ : box_beta_beta0 => true
  end.
  Definition gamma_eqb_fields : (gamma ->
        gamma -> bool) ->
       forall x : BinNums.positive,
       gamma_fields_t x ->
       gamma_fields_t x -> bool :=
  fun
    (_ : gamma ->
         gamma -> bool)
    (x : BinNums.positive) =>
  match
    x as i
    return
      gamma_fields_t i ->
      gamma_fields_t i -> bool
  with
  | BinNums.xI _ => fun _ _ : unit => true
  | BinNums.xO _ =>
      fun a b : box_gamma_gamma1 =>
      match a with
      | {|
          Box_gamma_gamma1_0 := Box_gamma_gamma1_0;
          Box_gamma_gamma1_1 := Box_gamma_gamma1_1
        |} =>
          match b with
          | {|
              Box_gamma_gamma1_0 := Box_gamma_gamma1_2;
              Box_gamma_gamma1_1 := Box_gamma_gamma1_3
            |} =>
              (alpha_eqb Box_gamma_gamma1_0
                 Box_gamma_gamma1_2 &&
               (beta_eqb Box_gamma_gamma1_1
                  Box_gamma_gamma1_3 &&
                true))%bool
          end
      end
  | BinNums.xH => fun _ _ : box_gamma_gamma0 => true
  end.
End TripleMutualEqbExpected.

Module Type TripleMutualEqbOKExpected.
  Include TripleMutualEqbExpected.
  Universe alpha_reali_u beta_reali_u gamma_reali_u.
  Constraint Set < alpha_reali_u.
  Constraint Set < beta_reali_u.
  Constraint Set < gamma_reali_u.
  Inductive is_alpha : alpha -> Type@{alpha_reali_u} :=
  | is_alpha0 : is_alpha alpha0
  | is_alpha1 (b : beta) (Pb : is_beta b) : is_alpha (alpha1 b)
  with is_beta : beta -> Type@{beta_reali_u} :=
  | is_beta0 : is_beta beta0
  | is_beta1 (g : gamma) (Pg : is_gamma g) : is_beta (beta1 g)
  with is_gamma : gamma -> Type@{gamma_reali_u} :=
  | is_gamma0 : is_gamma gamma0
  | is_gamma1 (a : alpha) (Pa : is_alpha a)
      (b : beta) (Pb : is_beta b) : is_gamma (gamma1 a b).
  Definition is_alpha_inhab : forall x : alpha, is_alpha x :=
  fix is_alpha_inhab_rec (x : alpha) : is_alpha x :=
    match x as i return is_alpha i with
    | alpha0 => is_alpha0
    | alpha1 b => is_alpha1 b (is_beta_inhab_rec b)
    end
  with is_beta_inhab_rec (x : beta) : is_beta x :=
    match x as i return is_beta i with
    | beta0 => is_beta0
    | beta1 g => is_beta1 g (is_gamma_inhab_rec g)
    end
  with is_gamma_inhab_rec (x : gamma) : is_gamma x :=
    match x as i return is_gamma i with
    | gamma0 => is_gamma0
    | gamma1 a b => is_gamma1 a (is_alpha_inhab_rec a) b (is_beta_inhab_rec b)
    end
  for
  is_alpha_inhab_rec.
  Definition is_beta_inhab : forall x : beta, is_beta x :=
  fix is_alpha_inhab_rec (x : alpha) : is_alpha x :=
    match x as i return is_alpha i with
    | alpha0 => is_alpha0
    | alpha1 b => is_alpha1 b (is_beta_inhab_rec b)
    end
  with is_beta_inhab_rec (x : beta) : is_beta x :=
    match x as i return is_beta i with
    | beta0 => is_beta0
    | beta1 g => is_beta1 g (is_gamma_inhab_rec g)
    end
  with is_gamma_inhab_rec (x : gamma) : is_gamma x :=
    match x as i return is_gamma i with
    | gamma0 => is_gamma0
    | gamma1 a b => is_gamma1 a (is_alpha_inhab_rec a) b (is_beta_inhab_rec b)
    end
  for
  is_beta_inhab_rec.
  Definition is_gamma_inhab : forall x : gamma, is_gamma x :=
  fix is_alpha_inhab_rec (x : alpha) : is_alpha x :=
    match x as i return is_alpha i with
    | alpha0 => is_alpha0
    | alpha1 b => is_alpha1 b (is_beta_inhab_rec b)
    end
  with is_beta_inhab_rec (x : beta) : is_beta x :=
    match x as i return is_beta i with
    | beta0 => is_beta0
    | beta1 g => is_beta1 g (is_gamma_inhab_rec g)
    end
  with is_gamma_inhab_rec (x : gamma) : is_gamma x :=
    match x as i return is_gamma i with
    | gamma0 => is_gamma0
    | gamma1 a b => is_gamma1 a (is_alpha_inhab_rec a) b (is_beta_inhab_rec b)
    end
  for
  is_gamma_inhab_rec.
  Definition alpha_induction : forall (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
         (P1 : forall _ : gamma, Type) (_ : P alpha0)
         (_ : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
         (_ : P0 beta0)
         (_ : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
         (_ : P1 gamma0)
         (_ : forall (a : alpha) (_ : is_alpha a) 
                (_ : P a) (b : beta) (_ : is_beta b) 
                (_ : P0 b),
              P1 (gamma1 a b))
         (s1 : alpha) (_ : is_alpha s1),
       P s1 :=
  fun (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
    (P1 : forall _ : gamma, Type) (His_alpha0 : P alpha0)
    (His_alpha1 : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
    (His_beta0 : P0 beta0)
    (His_beta1 : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
    (His_gamma0 : P1 gamma0)
    (His_gamma1 : forall (a : alpha) (_ : is_alpha a) 
                    (_ : P a) (b : beta) (_ : is_beta b) 
                    (_ : P0 b),
                  P1 (gamma1 a b)) =>
  fix is_alpha_induction_rec (s1 : alpha) (H : is_alpha s1) {struct H} :
      P s1 :=
    match H in is_alpha s2 return P s2 with
    | is_alpha0 => His_alpha0
    | is_alpha1 b Pb => His_alpha1 b Pb (is_beta_induction_rec b Pb)
    end
  with is_beta_induction_rec (s1 : beta) (H : is_beta s1) {struct H} : P0 s1 :=
    match H in is_beta s2 return P0 s2 with
    | is_beta0 => His_beta0
    | is_beta1 g Pg => His_beta1 g Pg (is_gamma_induction_rec g Pg)
    end
  with is_gamma_induction_rec (s1 : gamma) (H : is_gamma s1) {struct H} :
      P1 s1 :=
    match H in is_gamma s2 return P1 s2 with
    | is_gamma0 => His_gamma0
    | is_gamma1 a Pa b Pb =>
        His_gamma1 a Pa (is_alpha_induction_rec a Pa) b Pb
          (is_beta_induction_rec b Pb)
    end
  for
  is_alpha_induction_rec.
  Definition beta_induction : forall (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
         (P1 : forall _ : gamma, Type) (_ : P alpha0)
         (_ : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
         (_ : P0 beta0)
         (_ : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
         (_ : P1 gamma0)
         (_ : forall (a : alpha) (_ : is_alpha a) 
                (_ : P a) (b : beta) (_ : is_beta b) 
                (_ : P0 b),
              P1 (gamma1 a b))
         (s1 : beta) (_ : is_beta s1),
       P0 s1 :=
  fun (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
    (P1 : forall _ : gamma, Type) (His_alpha0 : P alpha0)
    (His_alpha1 : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
    (His_beta0 : P0 beta0)
    (His_beta1 : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
    (His_gamma0 : P1 gamma0)
    (His_gamma1 : forall (a : alpha) (_ : is_alpha a) 
                    (_ : P a) (b : beta) (_ : is_beta b) 
                    (_ : P0 b),
                  P1 (gamma1 a b)) =>
  fix is_alpha_induction_rec (s1 : alpha) (H : is_alpha s1) {struct H} :
      P s1 :=
    match H in is_alpha s2 return P s2 with
    | is_alpha0 => His_alpha0
    | is_alpha1 b Pb => His_alpha1 b Pb (is_beta_induction_rec b Pb)
    end
  with is_beta_induction_rec (s1 : beta) (H : is_beta s1) {struct H} : P0 s1 :=
    match H in is_beta s2 return P0 s2 with
    | is_beta0 => His_beta0
    | is_beta1 g Pg => His_beta1 g Pg (is_gamma_induction_rec g Pg)
    end
  with is_gamma_induction_rec (s1 : gamma) (H : is_gamma s1) {struct H} :
      P1 s1 :=
    match H in is_gamma s2 return P1 s2 with
    | is_gamma0 => His_gamma0
    | is_gamma1 a Pa b Pb =>
        His_gamma1 a Pa (is_alpha_induction_rec a Pa) b Pb
          (is_beta_induction_rec b Pb)
    end
  for
  is_beta_induction_rec.
  Definition gamma_induction : forall (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
         (P1 : forall _ : gamma, Type) (_ : P alpha0)
         (_ : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
         (_ : P0 beta0)
         (_ : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
         (_ : P1 gamma0)
         (_ : forall (a : alpha) (_ : is_alpha a) 
                (_ : P a) (b : beta) (_ : is_beta b) 
                (_ : P0 b),
              P1 (gamma1 a b))
         (s1 : gamma) (_ : is_gamma s1),
       P1 s1 :=
  fun (P : forall _ : alpha, Type) (P0 : forall _ : beta, Type)
    (P1 : forall _ : gamma, Type) (His_alpha0 : P alpha0)
    (His_alpha1 : forall (b : beta) (_ : is_beta b) (_ : P0 b), P (alpha1 b))
    (His_beta0 : P0 beta0)
    (His_beta1 : forall (g : gamma) (_ : is_gamma g) (_ : P1 g), P0 (beta1 g))
    (His_gamma0 : P1 gamma0)
    (His_gamma1 : forall (a : alpha) (_ : is_alpha a) 
                    (_ : P a) (b : beta) (_ : is_beta b) 
                    (_ : P0 b),
                  P1 (gamma1 a b)) =>
  fix is_alpha_induction_rec (s1 : alpha) (H : is_alpha s1) {struct H} :
      P s1 :=
    match H in is_alpha s2 return P s2 with
    | is_alpha0 => His_alpha0
    | is_alpha1 b Pb => His_alpha1 b Pb (is_beta_induction_rec b Pb)
    end
  with is_beta_induction_rec (s1 : beta) (H : is_beta s1) {struct H} : P0 s1 :=
    match H in is_beta s2 return P0 s2 with
    | is_beta0 => His_beta0
    | is_beta1 g Pg => His_beta1 g Pg (is_gamma_induction_rec g Pg)
    end
  with is_gamma_induction_rec (s1 : gamma) (H : is_gamma s1) {struct H} :
      P1 s1 :=
    match H in is_gamma s2 return P1 s2 with
    | is_gamma0 => His_gamma0
    | is_gamma1 a Pa b Pb =>
        His_gamma1 a Pa (is_alpha_induction_rec a Pa) b Pb
          (is_beta_induction_rec b Pb)
    end
  for
  is_gamma_induction_rec.
  Parameter alpha_eqb_correct : forall x : alpha, @eqb_correct_on alpha alpha_eqb x.
  Parameter beta_eqb_correct : forall x : beta, @eqb_correct_on beta beta_eqb x.
  Parameter gamma_eqb_correct : forall x : gamma, @eqb_correct_on gamma gamma_eqb x.
  Parameter alpha_eqb_refl : forall x : alpha, @eqb_refl_on alpha alpha_eqb x.
  Parameter beta_eqb_refl : forall x : beta, @eqb_refl_on beta beta_eqb x.
  Parameter gamma_eqb_refl : forall x : gamma, @eqb_refl_on gamma gamma_eqb x.
  Parameter alpha_eqb_OK : forall x1 x2 : alpha, reflect (@eq alpha x1 x2) (alpha_eqb x1 x2).
  Parameter beta_eqb_OK : forall x1 x2 : beta, reflect (@eq beta x1 x2) (beta_eqb x1 x2).
  Parameter gamma_eqb_OK : forall x1 x2 : gamma, reflect (@eq gamma x1 x2) (gamma_eqb x1 x2).
  Parameter alpha_eqb_OK_sumbool : forall x y : alpha, sumbool (@eq alpha x y) (not (@eq alpha x y)).
  Parameter beta_eqb_OK_sumbool : forall x y : beta, sumbool (@eq beta x y) (not (@eq beta x y)).
  Parameter gamma_eqb_OK_sumbool : forall x y : gamma, sumbool (@eq gamma x y) (not (@eq gamma x y)).
End TripleMutualEqbOKExpected.

Module Type ParametrizedTripleMutualBase.
  Include test_derive_corelib.Mutual.ParametrizedTriple.
End ParametrizedTripleMutualBase.

Module MutualMap <: MutualMapExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(map)] derive tree.

  Example tree_map_computes :
    tree_map (node (cons (node empty) empty)) = node (cons (node empty) empty).
  Proof. vm_compute. reflexivity. Qed.

  Example forest_map_computes :
    forest_map (cons (node empty) empty) = cons (node empty) empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualMap.

Module MutualLens <: MutualLensExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(lens)] derive tree.
End MutualLens.

Module MutualLensLaws <: MutualLensLawsExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(lens_laws)] derive tree.
End MutualLensLaws.

Module MutualParam1 <: MutualParam1Expected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(param1)] derive tree.

  Example is_tree_match_computes :
    (match is_node empty is_empty with
     | is_node f _ => node f
     end) = node empty.
  Proof. vm_compute. reflexivity. Qed.

  Example is_forest_match_computes :
    (match is_cons (node empty) (is_node empty is_empty) empty is_empty with
     | is_empty => empty
     | is_cons t _ f _ => cons t f
     end) = cons (node empty) empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualParam1.

Module MutualParam1Congr <: MutualParam1CongrExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(param1_congr)] derive tree.

  Example congr_is_node_computes :
    congr_is_node empty is_empty is_empty eq_refl = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

  Example congr_is_cons_computes :
    congr_is_cons (node empty) (is_node empty is_empty) (is_node empty is_empty)
      eq_refl empty is_empty is_empty eq_refl = eq_refl.
  Proof. vm_compute. reflexivity. Qed.
End MutualParam1Congr.

Module MutualParam1Trivial <: MutualParam1TrivialExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(param1_trivial)] derive tree.

  Example is_tree_inhab_computes :
    is_tree_inhab (node empty) = is_node empty is_empty.
  Proof. vm_compute. reflexivity. Qed.

  Example is_forest_inhab_computes :
    is_forest_inhab (cons (node empty) empty) =
    is_cons (node empty) (is_node empty is_empty) empty is_empty.
  Proof. vm_compute. reflexivity. Qed.

  Example is_tree_trivial_witness_computes :
    projT1 (is_tree_trivial (node empty)) = is_node empty is_empty.
  Proof. vm_compute. reflexivity. Qed.

  Example is_forest_trivial_witness_computes :
    projT1 (is_forest_trivial (cons (node empty) empty)) =
    is_cons (node empty) (is_node empty is_empty) empty is_empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualParam1Trivial.

Module MutualParam1Functor <: MutualParam1FunctorExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(param1_functor)] derive tree.

  Example is_tree_functor_computes :
    is_tree_functor (node empty) (is_node empty is_empty) = is_node empty is_empty.
  Proof. vm_compute. reflexivity. Qed.

  Example is_forest_functor_computes :
    is_forest_functor (cons (node empty) empty)
      (is_cons (node empty) (is_node empty is_empty) empty is_empty) =
    is_cons (node empty) (is_node empty is_empty) empty is_empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualParam1Functor.

Module MutualParam2 <: MutualParam2Expected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(param2)] derive tree.

  Example tree_R_match_computes :
    (match node_R empty empty empty_R with
     | node_R f1 _ _ => node f1
     end) = node empty.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_R_match_computes :
    (match cons_R (node empty) (node empty) (node_R empty empty empty_R)
             empty empty empty_R with
     | empty_R => empty
     | cons_R t1 _ _ f1 _ _ => cons t1 f1
     end) = cons (node empty) empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualParam2.

Module MutualInduction <: MutualInductionExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(induction)] derive tree.

  Example tree_induction_computes :
    tree_induction
      (fun _ => nat) (fun _ => nat)
      (fun _ _ q => S q)
      0
      (fun _ _ pt _ _ qf => S (pt + qf))
      (node empty) (is_node empty is_empty) = 1.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_induction_computes :
    forest_induction
      (fun _ => nat) (fun _ => nat)
      (fun _ _ q => S q)
      0
      (fun _ _ pt _ _ qf => S (pt + qf))
      (cons (node empty) empty)
      (is_cons (node empty) (is_node empty is_empty) empty is_empty) = 2.
  Proof. vm_compute. reflexivity. Qed.
End MutualInduction.

Module MutualTag <: MutualTagExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(tag)] derive tree.

  Example tree_tag_computes : tree_tag (node empty) = xH.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_tag_empty_computes : forest_tag empty = xH.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_tag_cons_computes : forest_tag (cons (node empty) empty) = xO xH.
  Proof. vm_compute. reflexivity. Qed.
End MutualTag.

Module MutualFields <: MutualFieldsExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(fields)] derive tree.

  Example tree_construct_computes :
    tree_construct (tree_tag (node empty)) (tree_fields (node empty)) = Some (node empty).
  Proof. vm_compute. reflexivity. Qed.

  Example forest_construct_computes :
    forest_construct (forest_tag (cons (node empty) empty))
      (forest_fields (cons (node empty) empty)) = Some (cons (node empty) empty).
  Proof. vm_compute. reflexivity. Qed.
End MutualFields.

Module MutualEqb <: MutualEqbExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(eqb)] derive tree.

  Example tree_eqb_computes_equal :
    tree_eqb (node empty) (node empty) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example tree_eqb_computes_different :
    tree_eqb (node empty) (node (cons (node empty) empty)) = false.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_eqb_computes_equal :
    forest_eqb (cons (node empty) empty) (cons (node empty) empty) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_eqb_computes_different :
    forest_eqb empty (cons (node empty) empty) = false.
  Proof. vm_compute. reflexivity. Qed.
End MutualEqb.

Module NonRecursiveMutualEqb.
  Include test_derive_corelib.Mutual.NonRecursive.

  #[only(eqb)] derive color.

  Example color_eqb_computes_equal : color_eqb red red = true.
  Proof. vm_compute. reflexivity. Qed.

  Example color_eqb_computes_different : color_eqb red blue = false.
  Proof. vm_compute. reflexivity. Qed.

  Example shape_eqb_computes_equal : shape_eqb circle circle = true.
  Proof. vm_compute. reflexivity. Qed.

  Example shape_eqb_computes_different : shape_eqb circle square = false.
  Proof. vm_compute. reflexivity. Qed.
End NonRecursiveMutualEqb.

Module NonRecursiveMutualParam1.
  Include test_derive_corelib.Mutual.NonRecursive.

  #[only(param1)] derive color.

  Check is_color : color -> Type.
  Check is_shape : shape -> Type.
  Check is_red : is_color red.
  Check is_circle : is_shape circle.
End NonRecursiveMutualParam1.

Module NonRecursiveMutualParam2.
  Include test_derive_corelib.Mutual.NonRecursive.

  #[only(param2)] derive color.

  Check color_R : color -> color -> Set.
  Check shape_R : shape -> shape -> Set.
  Check red_R : color_R red red.
  Check circle_R : shape_R circle circle.
End NonRecursiveMutualParam2.

Module Type ValueParamMutualBase.
  Inductive a (n : nat) : Type :=
  | ak (b0 : b)
  with b (n : nat) : Type :=
  | bk (a0 : a).
End ValueParamMutualBase.

Module Type ValueParamMutualEqbExpected.
  Include ValueParamMutualBase.
  Definition a_tag : forall n : nat, a n -> BinNums.positive :=
  fun (n : nat) (i : a n) =>
  match i with
  | ak _ _ => BinNums.xH
  end.
  Definition b_tag : forall n : nat, b n -> BinNums.positive :=
  fun (n : nat) (i : b n) =>
  match i with
  | bk _ _ => BinNums.xH
  end.
  Record box_a_ak (n : nat) : Type := Box_a_ak { Box_a_ak_0 : b n }.
  Record box_b_bk (n : nat) : Type := Box_b_bk { Box_b_bk_0 : a n }.
  Definition a_fields_t : nat -> BinNums.positive -> Type :=
  fun n _ => box_a_ak n.
  Definition b_fields_t : nat -> BinNums.positive -> Type :=
  fun n _ => box_b_bk n.
  Definition a_fields : forall (n : nat) (i : a n), a_fields_t n (a_tag n i) :=
  fun (n : nat) (i : a n) =>
  match i as i0 return a_fields_t n (a_tag n i0) with
  | ak _ b0 => {| Box_a_ak_0 := b0 |}
  end.
  Definition b_fields : forall (n : nat) (i : b n), b_fields_t n (b_tag n i) :=
  fun (n : nat) (i : b n) =>
  match i as i0 return b_fields_t n (b_tag n i0) with
  | bk _ a0 => {| Box_b_bk_0 := a0 |}
  end.
  Definition a_construct : forall n : nat, BinNums.positive -> a_fields_t n BinNums.xH -> option (a n) :=
  fun (n : nat) (_ : BinNums.positive) (bx : box_a_ak n) =>
  match bx with
  | {| Box_a_ak_0 := b0 |} => Some (ak n b0)
  end.
  Definition b_construct : forall n : nat, BinNums.positive -> b_fields_t n BinNums.xH -> option (b n) :=
  fun (n : nat) (_ : BinNums.positive) (bx : box_b_bk n) =>
  match bx with
  | {| Box_b_bk_0 := a0 |} => Some (bk n a0)
  end.
  Parameter a_constructP : forall (n : nat) (i : a n),
       a_construct n (a_tag n i) (a_fields n i) = Some i.
  Parameter b_constructP : forall (n : nat) (i : b n),
       b_construct n (b_tag n i) (b_fields n i) = Some i.
  Definition a_eqb : forall x y : nat, a x -> a y -> bool :=
  fun x y : nat =>
  fix a (x1 : a x) (x2 : a y) {struct x1} : bool :=
    match x1 with
    | ak _ b0 =>
        eqb_core_defs.eqb_body (tagB:=a_tag y)
          (fields_tA:=fun _ : BinNums.positive => box_a_ak x)
          (fields_tB:=a_fields_t y) (a_fields y)
          (fun (_ : BinNums.positive) (a0 : box_a_ak x) (b1 : box_a_ak y) =>
           match a0 with
           | {| Box_a_ak_0 := Box_a_ak_0 |} =>
               match b1 with
               | {| Box_a_ak_0 := Box_a_ak_1 |} =>
                   (b Box_a_ak_0 Box_a_ak_1 && true)%bool
               end
           end)
          (t1:=a_tag x (ak x b0)) {| Box_a_ak_0 := b0 |} x2
    end
  with b (x1 : b x) (x2 : b y) {struct x1} : bool :=
    match x1 with
    | bk _ a0 =>
        eqb_core_defs.eqb_body (tagB:=b_tag y)
          (fields_tA:=fun _ : BinNums.positive => box_b_bk x)
          (fields_tB:=b_fields_t y) (b_fields y)
          (fun (_ : BinNums.positive) (a1 : box_b_bk x) (b0 : box_b_bk y) =>
           match a1 with
           | {| Box_b_bk_0 := Box_b_bk_0 |} =>
               match b0 with
               | {| Box_b_bk_0 := Box_b_bk_1 |} =>
                   (a Box_b_bk_0 Box_b_bk_1 && true)%bool
               end
           end)
          (t1:=b_tag x (bk x a0)) {| Box_b_bk_0 := a0 |} x2
    end
  for a.
  Definition b_eqb : forall x y : nat, b x -> b y -> bool :=
  fun x y : nat =>
  fix a (x1 : a x) (x2 : a y) {struct x1} : bool :=
    match x1 with
    | ak _ b0 =>
        eqb_core_defs.eqb_body (tagB:=a_tag y)
          (fields_tA:=fun _ : BinNums.positive => box_a_ak x)
          (fields_tB:=a_fields_t y) (a_fields y)
          (fun (_ : BinNums.positive) (a0 : box_a_ak x) (b1 : box_a_ak y) =>
           match a0 with
           | {| Box_a_ak_0 := Box_a_ak_0 |} =>
               match b1 with
               | {| Box_a_ak_0 := Box_a_ak_1 |} =>
                   (b Box_a_ak_0 Box_a_ak_1 && true)%bool
               end
           end)
          (t1:=a_tag x (ak x b0)) {| Box_a_ak_0 := b0 |} x2
    end
  with b (x1 : b x) (x2 : b y) {struct x1} : bool :=
    match x1 with
    | bk _ a0 =>
        eqb_core_defs.eqb_body (tagB:=b_tag y)
          (fields_tA:=fun _ : BinNums.positive => box_b_bk x)
          (fields_tB:=b_fields_t y) (b_fields y)
          (fun (_ : BinNums.positive) (a1 : box_b_bk x) (b0 : box_b_bk y) =>
           match a1 with
           | {| Box_b_bk_0 := Box_b_bk_0 |} =>
               match b0 with
               | {| Box_b_bk_0 := Box_b_bk_1 |} =>
                   (a Box_b_bk_0 Box_b_bk_1 && true)%bool
               end
           end)
          (t1:=b_tag x (bk x a0)) {| Box_b_bk_0 := a0 |} x2
    end
  for b.
  Definition a_eqb_fields : forall x y : nat,
       (a x -> a y -> bool) ->
       BinNums.positive -> box_a_ak x -> box_a_ak y -> bool :=
  fun (x y : nat) (_ : a x -> a y -> bool) (_ : BinNums.positive)
      (a : box_a_ak x) (b : box_a_ak y) =>
  match a with
  | {| Box_a_ak_0 := Box_a_ak_0 |} =>
      match b with
      | {| Box_a_ak_0 := Box_a_ak_1 |} =>
          (b_eqb x y Box_a_ak_0 Box_a_ak_1 && true)%bool
      end
  end.
  Definition b_eqb_fields : forall x y : nat,
       (b x -> b y -> bool) ->
       BinNums.positive -> box_b_bk x -> box_b_bk y -> bool :=
  fun (x y : nat) (_ : b x -> b y -> bool) (_ : BinNums.positive)
      (a : box_b_bk x) (b : box_b_bk y) =>
  match a with
  | {| Box_b_bk_0 := Box_b_bk_0 |} =>
      match b with
      | {| Box_b_bk_0 := Box_b_bk_1 |} =>
          (a_eqb x y Box_b_bk_0 Box_b_bk_1 && true)%bool
      end
  end.
End ValueParamMutualEqbExpected.

Module ValueParamMutualEqb <: ValueParamMutualEqbExpected.
  Inductive a (n : nat) : Type :=
  | ak (b0 : b)
  with b (n : nat) : Type :=
  | bk (a0 : a).

  #[only(eqb)] derive a.
End ValueParamMutualEqb.

Module MutualEqbCorrect <: MutualEqbCorrectExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(eqbcorrect)] derive tree.

  Ltac transparent_function c :=
    let t := eval cbv delta [c] in c in
    lazymatch t with
    | fun _ => _ => idtac
    | _ => fail 1 "expected" c "to unfold to a function"
    end.

  Example tree_eqb_refl_is_transparent : True.
  Proof. transparent_function tree_eqb_refl. exact I. Qed.

  Example forest_eqb_refl_is_transparent : True.
  Proof. transparent_function forest_eqb_refl. exact I. Qed.

  Example tree_eqb_correct_is_transparent : True.
  Proof. transparent_function tree_eqb_correct. exact I. Qed.

  Example forest_eqb_correct_is_transparent : True.
  Proof. transparent_function forest_eqb_correct. exact I. Qed.
End MutualEqbCorrect.

Module MutualEqbOK <: MutualEqbOKExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(eqbOK)] derive tree.
End MutualEqbOK.

Module MutualIsK <: MutualIsKExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(isK)] derive tree.

  Example tree_is_node_computes : tree_is_node (node empty) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_is_empty_computes : forest_is_empty empty = true.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_is_cons_computes : forest_is_cons (cons (node empty) empty) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_is_empty_rejects_cons : forest_is_empty (cons (node empty) empty) = false.
  Proof. vm_compute. reflexivity. Qed.
End MutualIsK.

Module MutualProjK <: MutualProjKExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(projK)] derive tree.

  Example tree_projnode1_computes :
    tree_projnode1 empty (node (cons (node empty) empty)) = cons (node empty) empty.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_projcons1_computes :
    forest_projcons1 (node empty) empty (cons (node empty) empty) = node empty.
  Proof. vm_compute. reflexivity. Qed.

  Example forest_projcons2_computes :
    forest_projcons2 (node empty) empty (cons (node empty) (cons (node empty) empty)) =
    cons (node empty) empty.
  Proof. vm_compute. reflexivity. Qed.
End MutualProjK.

Module MutualBcongr <: MutualBcongrExpected.
  Include test_derive_corelib.Mutual.Tree.

  #[only(bcongr)] derive tree.

  Example tree_bcongr_node_works :
    reflect (node empty = node empty) true.
  Proof. exact (tree_bcongr_node empty empty true (ReflectT _ eq_refl)). Qed.

  Example forest_bcongr_cons_works :
    reflect (cons (node empty) empty = cons (node empty) empty) true.
  Proof.
    exact (forest_bcongr_cons (node empty) (node empty) true (ReflectT _ eq_refl)
             empty empty true (ReflectT _ eq_refl)).
  Qed.
End MutualBcongr.

Module ParametrizedMutualMap <: ParametrizedMutualMapExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(map)] derive ptree.

  Example ptree_map_computes :
    ptree_map nat bool Nat.even (pnode nat 2 (pempty nat)) =
    pnode bool true (pempty bool).
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_map_computes :
    pforest_map nat bool Nat.even
      (pcons nat (pnode nat 3 (pempty nat)) (pempty nat)) =
    pcons bool (pnode bool false (pempty bool)) (pempty bool).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualMap.

Module ParametrizedMutualLens <: ParametrizedMutualLensExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(lens)] derive ptree.
End ParametrizedMutualLens.

Module ParametrizedMutualLensLaws <: ParametrizedMutualLensLawsExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(lens_laws)] derive ptree.
End ParametrizedMutualLensLaws.

Module ParametrizedMutualParam1 <: ParametrizedMutualParam1Expected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1)] derive ptree.

  Example is_ptree_match_computes :
    (match is_pnode nat (fun _ => unit) 2 tt (pempty nat)
             (is_pempty nat (fun _ => unit))
       in is_ptree _ _ _ return ptree nat with
     | is_pnode _ _ x _ f _ => pnode nat x f
     end) = pnode nat 2 (pempty nat).
  Proof. vm_compute. reflexivity. Qed.

  Example is_pforest_match_computes :
    (match is_pcons nat (fun _ => unit) (pnode nat 2 (pempty nat))
             (is_pnode nat (fun _ => unit) 2 tt (pempty nat)
               (is_pempty nat (fun _ => unit)))
             (pempty nat) (is_pempty nat (fun _ => unit))
       in is_pforest _ _ _ return pforest nat with
     | is_pempty _ _ => pempty nat
     | is_pcons _ _ t _ f _ => pcons nat t f
     end) = pcons nat (pnode nat 2 (pempty nat)) (pempty nat).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualParam1.

Module ParametrizedMutualParam1Congr <: ParametrizedMutualParam1CongrExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1_congr)] derive ptree.

  Example congr_is_pnode_computes :
    congr_is_pnode nat (fun _ => unit) 2 tt tt eq_refl
      (pempty nat) (is_pempty nat (fun _ => unit))
      (is_pempty nat (fun _ => unit)) eq_refl = eq_refl.
  Proof. vm_compute. reflexivity. Qed.

  Example congr_is_pcons_computes :
    congr_is_pcons nat (fun _ => unit) (pnode nat 2 (pempty nat))
      (is_pnode nat (fun _ => unit) 2 tt (pempty nat)
        (is_pempty nat (fun _ => unit)))
      (is_pnode nat (fun _ => unit) 2 tt (pempty nat)
        (is_pempty nat (fun _ => unit))) eq_refl
      (pempty nat) (is_pempty nat (fun _ => unit))
      (is_pempty nat (fun _ => unit)) eq_refl = eq_refl.
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualParam1Congr.

Module ParametrizedMutualParam1Trivial <: ParametrizedMutualParam1TrivialExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1_trivial)] derive ptree.

  Check is_ptree_inhab : forall A PA,
    param1.full A PA -> param1.full (ptree A) (is_ptree A PA).
  Check is_pforest_inhab : forall A PA,
    param1.full A PA -> param1.full (pforest A) (is_pforest A PA).
  Check is_ptree_trivial : forall A PA,
    param1.trivial A PA -> param1.trivial (ptree A) (is_ptree A PA).
  Check is_pforest_trivial : forall A PA,
    param1.trivial A PA -> param1.trivial (pforest A) (is_pforest A PA).

  Definition unit_trivial : param1.trivial nat (fun _ => unit) :=
    fun _ => existT _ tt (fun y => match y with tt => eq_refl end).

  Example is_ptree_trivial_computes :
    param1.trivial_full _ _
      (is_ptree_trivial nat (fun _ => unit) unit_trivial)
      (pnode nat 0 (pempty nat)) =
    is_pnode nat (fun _ => unit) 0 tt (pempty nat)
      (is_pempty nat (fun _ => unit)).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualParam1Trivial.

Module ParametrizedMutualParam1Functor <: ParametrizedMutualParam1FunctorExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param1_functor)] derive ptree.
End ParametrizedMutualParam1Functor.

Module ParametrizedMutualParam2 <: ParametrizedMutualParam2Expected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(param2)] derive ptree.

  Definition nat_eq_relation := fun x y : nat => x = y.
  Definition pnode_R_example :=
    pnode_R nat nat nat_eq_relation 2 2 eq_refl
      (pempty nat) (pempty nat) (pempty_R nat nat nat_eq_relation).

  Example ptree_R_match_computes :
    (match pnode_R_example in ptree_R _ _ _ _ _ return ptree nat with
     | pnode_R _ _ _ x1 _ _ f1 _ _ => pnode nat x1 f1
     end) = pnode nat 2 (pempty nat).
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_R_match_computes :
    (match pcons_R nat nat nat_eq_relation
             (pnode nat 2 (pempty nat)) (pnode nat 2 (pempty nat)) pnode_R_example
             (pempty nat) (pempty nat) (pempty_R nat nat nat_eq_relation)
       in pforest_R _ _ _ _ _ return pforest nat with
     | pempty_R _ _ _ => pempty nat
     | pcons_R _ _ _ t1 _ _ f1 _ _ => pcons nat t1 f1
     end) = pcons nat (pnode nat 2 (pempty nat)) (pempty nat).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualParam2.

Module ParametrizedMutualInduction <: ParametrizedMutualInductionExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(induction)] derive ptree.
End ParametrizedMutualInduction.

Module ParametrizedMutualTag <: ParametrizedMutualTagExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(tag)] derive ptree.

  Example ptree_tag_computes :
    ptree_tag nat (pnode nat 2 (pempty nat)) = xH.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_tag_empty_computes : pforest_tag nat (pempty nat) = xH.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_tag_cons_computes :
    pforest_tag nat (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)) = xO xH.
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualTag.

Module ParametrizedMutualFields <: ParametrizedMutualFieldsExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(fields)] derive ptree.

  Example ptree_construct_computes :
    ptree_construct nat (ptree_tag nat (pnode nat 2 (pempty nat)))
      (ptree_fields nat (pnode nat 2 (pempty nat))) = Some (pnode nat 2 (pempty nat)).
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_construct_computes :
    pforest_construct nat
      (pforest_tag nat (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)))
      (pforest_fields nat (pcons nat (pnode nat 2 (pempty nat)) (pempty nat))) =
    Some (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualFields.

Module ParametrizedMutualEqb <: ParametrizedMutualEqbExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(eqb)] derive ptree.

  Example ptree_eqb_computes_equal :
    ptree_eqb nat Nat.eqb (pnode nat 2 (pempty nat)) (pnode nat 2 (pempty nat)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example ptree_eqb_computes_different :
    ptree_eqb nat Nat.eqb (pnode nat 2 (pempty nat)) (pnode nat 3 (pempty nat)) = false.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_eqb_computes_equal :
    pforest_eqb nat Nat.eqb
      (pcons nat (pnode nat 2 (pempty nat)) (pempty nat))
      (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_eqb_computes_different :
    pforest_eqb nat Nat.eqb
      (pcons nat (pnode nat 2 (pempty nat)) (pempty nat))
      (pcons nat (pnode nat 3 (pempty nat)) (pempty nat)) = false.
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualEqb.

Module ParametrizedMutualEqbCorrect <: ParametrizedMutualEqbCorrectExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(eqbcorrect)] derive ptree.
End ParametrizedMutualEqbCorrect.

Module ParametrizedMutualEqbOK <: ParametrizedMutualEqbOKExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(eqbOK)] derive ptree.
End ParametrizedMutualEqbOK.

Module ParametrizedMutualIsK <: ParametrizedMutualIsKExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(isK)] derive ptree.

  Example ptree_is_pnode_computes :
    ptree_is_pnode nat (pnode nat 2 (pempty nat)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_is_pempty_computes : pforest_is_pempty nat (pempty nat) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_is_pcons_computes :
    pforest_is_pcons nat (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)) = true.
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualIsK.

Module ParametrizedMutualProjK <: ParametrizedMutualProjKExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(projK)] derive ptree.

  Example ptree_projpnode1_computes :
    ptree_projpnode1 nat 0 (pempty nat) (pnode nat 2 (pempty nat)) = 2.
  Proof. vm_compute. reflexivity. Qed.

  Example ptree_projpnode2_computes :
    ptree_projpnode2 nat 0 (pempty nat) (pnode nat 2 (pcons nat (pnode nat 3 (pempty nat)) (pempty nat))) =
    pcons nat (pnode nat 3 (pempty nat)) (pempty nat).
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_projpcons1_computes :
    pforest_projpcons1 nat (pnode nat 0 (pempty nat)) (pempty nat)
      (pcons nat (pnode nat 2 (pempty nat)) (pempty nat)) = pnode nat 2 (pempty nat).
  Proof. vm_compute. reflexivity. Qed.

  Example pforest_projpcons2_computes :
    pforest_projpcons2 nat (pnode nat 0 (pempty nat)) (pempty nat)
      (pcons nat (pnode nat 2 (pempty nat)) (pcons nat (pnode nat 3 (pempty nat)) (pempty nat))) =
    pcons nat (pnode nat 3 (pempty nat)) (pempty nat).
  Proof. vm_compute. reflexivity. Qed.
End ParametrizedMutualProjK.

Module ParametrizedMutualBcongr <: ParametrizedMutualBcongrExpected.
  Include test_derive_corelib.Mutual.ParametrizedTree.

  #[only(bcongr)] derive ptree.

  Example ptree_bcongr_pnode_works :
    reflect (pnode nat 2 (pempty nat) = pnode nat 2 (pempty nat)) true.
  Proof.
    exact (ptree_bcongr_pnode nat 2 2 true (ReflectT _ eq_refl)
             (pempty nat) (pempty nat) true (ReflectT _ eq_refl)).
  Qed.

  Example pforest_bcongr_pcons_works :
    reflect (pcons nat (pnode nat 2 (pempty nat)) (pempty nat) =
             pcons nat (pnode nat 2 (pempty nat)) (pempty nat)) true.
  Proof.
    exact (pforest_bcongr_pcons nat
             (pnode nat 2 (pempty nat)) (pnode nat 2 (pempty nat)) true (ReflectT _ eq_refl)
             (pempty nat) (pempty nat) true (ReflectT _ eq_refl)).
  Qed.
End ParametrizedMutualBcongr.

Module TripleMutualMapFromGamma <: TripleMutualMapExpected.
  Include test_derive_corelib.Mutual.Triple.

  #[only(map)] derive gamma.

  Example alpha_map_computes :
    alpha_map (alpha1 (beta1 gamma0)) = alpha1 (beta1 gamma0).
  Proof. vm_compute. reflexivity. Qed.

  Example beta_map_computes : beta_map (beta1 gamma0) = beta1 gamma0.
  Proof. vm_compute. reflexivity. Qed.

  Example gamma_map_computes :
    gamma_map (gamma1 (alpha1 beta0) beta0) = gamma1 (alpha1 beta0) beta0.
  Proof. vm_compute. reflexivity. Qed.
End TripleMutualMapFromGamma.

Module TripleMutualEqbFromAlpha <: TripleMutualEqbExpected.
  Include test_derive_corelib.Mutual.Triple.

  #[only(eqb)] derive alpha.
End TripleMutualEqbFromAlpha.

Module TripleMutualEqbFromBeta <: TripleMutualEqbExpected.
  Include test_derive_corelib.Mutual.Triple.

  #[only(eqb)] derive beta.
End TripleMutualEqbFromBeta.

Module TripleMutualEqbFromGamma <: TripleMutualEqbExpected.
  Include test_derive_corelib.Mutual.Triple.

  #[only(eqb)] derive gamma.
End TripleMutualEqbFromGamma.

Module TripleMutualEqbOKFromBeta <: TripleMutualEqbOKExpected.
  Include test_derive_corelib.Mutual.Triple.

  #[only(eqbOK)] derive beta.

  Example alpha_eqb_computes_equal : alpha_eqb (alpha1 beta0) (alpha1 beta0) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example alpha_eqb_computes_different : alpha_eqb alpha0 (alpha1 beta0) = false.
  Proof. vm_compute. reflexivity. Qed.

  Example beta_eqb_computes_equal : beta_eqb (beta1 gamma0) (beta1 gamma0) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example gamma_eqb_computes_different :
    gamma_eqb (gamma1 alpha0 beta0) (gamma1 (alpha1 beta0) beta0) = false.
  Proof. vm_compute. reflexivity. Qed.
End TripleMutualEqbOKFromBeta.

Module Type ParametrizedTripleMutualEqbOKExpected.
  Include ParametrizedTripleMutualBase.
  Definition palpha_tag : forall A : Type, palpha A -> positive :=
  fun (A : Type) (i : palpha A) =>
  match i with
  | palpha0 _ => xH
  | palpha1 _ _ _ => xO xH
  end.
  Definition pbeta_tag : forall A : Type, pbeta A -> positive :=
  fun (A : Type) (i : pbeta A) =>
  match i with
  | pbeta0 _ => xH
  | pbeta1 _ _ => xO xH
  end.
  Definition pgamma_tag : forall A : Type, pgamma A -> positive :=
  fun (A : Type) (i : pgamma A) =>
  match i with
  | pgamma0 _ => xH
  | pgamma1 _ _ _ => xO xH
  end.
  Record box_palpha_palpha0 (A : Type) : Type := Box_palpha_palpha0 {}.
  Record box_palpha_palpha1 (A : Type) : Type := Box_palpha_palpha1 {
    Box_palpha_palpha1_0 : A;
    Box_palpha_palpha1_1 : pbeta A;
  }.
  Record box_pbeta_pbeta0 (A : Type) : Type := Box_pbeta_pbeta0 {}.
  Record box_pbeta_pbeta1 (A : Type) : Type := Box_pbeta_pbeta1 {
    Box_pbeta_pbeta1_0 : pgamma A;
  }.
  Record box_pgamma_pgamma0 (A : Type) : Type := Box_pgamma_pgamma0 {}.
  Record box_pgamma_pgamma1 (A : Type) : Type := Box_pgamma_pgamma1 {
    Box_pgamma_pgamma1_0 : palpha A;
    Box_pgamma_pgamma1_1 : pbeta A;
  }.
  Definition palpha_fields_t : Type -> positive -> Type :=
  fun (A : Type) (i : positive) =>
  match i with
  | xI _ => unit
  | xO _ => box_palpha_palpha1 A
  | xH => box_palpha_palpha0 A
  end.
  Definition pbeta_fields_t : Type -> positive -> Type :=
  fun (A : Type) (i : positive) =>
  match i with
  | xI _ => unit
  | xO _ => box_pbeta_pbeta1 A
  | xH => box_pbeta_pbeta0 A
  end.
  Definition pgamma_fields_t : Type -> positive -> Type :=
  fun (A : Type) (i : positive) =>
  match i with
  | xI _ => unit
  | xO _ => box_pgamma_pgamma1 A
  | xH => box_pgamma_pgamma0 A
  end.
  Definition palpha_fields :
       forall (A : Type) (i : palpha A), palpha_fields_t A (palpha_tag A i) :=
  fun (A : Type) (i : palpha A) =>
  match i with
  | palpha0 _ => Box_palpha_palpha0 A
  | palpha1 _ x b => {| Box_palpha_palpha1_0 := x; Box_palpha_palpha1_1 := b |}
  end.
  Definition pbeta_fields :
       forall (A : Type) (i : pbeta A), pbeta_fields_t A (pbeta_tag A i) :=
  fun (A : Type) (i : pbeta A) =>
  match i with
  | pbeta0 _ => Box_pbeta_pbeta0 A
  | pbeta1 _ g => {| Box_pbeta_pbeta1_0 := g |}
  end.
  Definition pgamma_fields :
       forall (A : Type) (i : pgamma A), pgamma_fields_t A (pgamma_tag A i) :=
  fun (A : Type) (i : pgamma A) =>
  match i with
  | pgamma0 _ => Box_pgamma_pgamma0 A
  | pgamma1 _ a b => {| Box_pgamma_pgamma1_0 := a; Box_pgamma_pgamma1_1 := b |}
  end.
  Definition palpha_eqb : forall A : Type,
       (A -> A -> bool) -> palpha A -> palpha A -> bool :=
  fun (a : Type) (eqA : a -> a -> bool) =>
  fix palpha (x1 x2 : palpha a) {struct x1} : bool :=
    match x1 with
    | palpha0 _ =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x : positive =>
           match x as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha0 a)) (Box_palpha_palpha0 a) x2
    | palpha1 _ x b =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x0 : positive =>
           match x0 as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b0 : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b0 with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha1 a x b))
          {| Box_palpha_palpha1_0 := x; Box_palpha_palpha1_1 := b |} x2
    end
  with pbeta (x1 x2 : pbeta a) {struct x1} : bool :=
    match x1 with
    | pbeta0 _ =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta0 a)) (Box_pbeta_pbeta0 a) x2
    | pbeta1 _ g =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta1 a g)) {| Box_pbeta_pbeta1_0 := g |} x2
    end
  with pgamma (x1 x2 : pgamma a) {struct x1} : bool :=
    match x1 with
    | pgamma0 _ =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pgamma_pgamma1 a =>
               match a0 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma0 a)) (Box_pgamma_pgamma0 a) x2
    | pgamma1 _ a0 b =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a1 b0 : box_pgamma_pgamma1 a =>
               match a1 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b0 with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma1 a a0 b))
          {| Box_pgamma_pgamma1_0 := a0; Box_pgamma_pgamma1_1 := b |} x2
    end
  for palpha.
  Definition pbeta_eqb : forall A : Type,
       (A -> A -> bool) -> pbeta A -> pbeta A -> bool :=
  fun (a : Type) (eqA : a -> a -> bool) =>
  fix palpha (x1 x2 : palpha a) {struct x1} : bool :=
    match x1 with
    | palpha0 _ =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x : positive =>
           match x as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha0 a)) (Box_palpha_palpha0 a) x2
    | palpha1 _ x b =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x0 : positive =>
           match x0 as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b0 : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b0 with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha1 a x b))
          {| Box_palpha_palpha1_0 := x; Box_palpha_palpha1_1 := b |} x2
    end
  with pbeta (x1 x2 : pbeta a) {struct x1} : bool :=
    match x1 with
    | pbeta0 _ =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta0 a)) (Box_pbeta_pbeta0 a) x2
    | pbeta1 _ g =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta1 a g)) {| Box_pbeta_pbeta1_0 := g |} x2
    end
  with pgamma (x1 x2 : pgamma a) {struct x1} : bool :=
    match x1 with
    | pgamma0 _ =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pgamma_pgamma1 a =>
               match a0 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma0 a)) (Box_pgamma_pgamma0 a) x2
    | pgamma1 _ a0 b =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a1 b0 : box_pgamma_pgamma1 a =>
               match a1 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b0 with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma1 a a0 b))
          {| Box_pgamma_pgamma1_0 := a0; Box_pgamma_pgamma1_1 := b |} x2
    end
  for pbeta.
  Definition pgamma_eqb : forall A : Type,
       (A -> A -> bool) -> pgamma A -> pgamma A -> bool :=
  fun (a : Type) (eqA : a -> a -> bool) =>
  fix palpha (x1 x2 : palpha a) {struct x1} : bool :=
    match x1 with
    | palpha0 _ =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x : positive =>
           match x as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha0 a)) (Box_palpha_palpha0 a) x2
    | palpha1 _ x b =>
        eqb_body (tagB:=palpha_tag a)
          (fields_tA:=palpha_fields_t a) (fields_tB:=palpha_fields_t a)
          (palpha_fields a)
          (fun x0 : positive =>
           match x0 as i return palpha_fields_t a i -> palpha_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b0 : box_palpha_palpha1 a =>
               match a0 with
               | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_0;
                    Box_palpha_palpha1_1 := Box_palpha_palpha1_1 |} =>
                   match b0 with
                   | {| Box_palpha_palpha1_0 := Box_palpha_palpha1_2;
                        Box_palpha_palpha1_1 := Box_palpha_palpha1_3 |} =>
                       [&& eqA Box_palpha_palpha1_0 Box_palpha_palpha1_2,
                           pbeta Box_palpha_palpha1_1 Box_palpha_palpha1_3 & true]
                   end
               end
           | xH => fun _ : box_palpha_palpha0 a => xpredT
           end)
          (t1:=palpha_tag a (palpha1 a x b))
          {| Box_palpha_palpha1_0 := x; Box_palpha_palpha1_1 := b |} x2
    end
  with pbeta (x1 x2 : pbeta a) {struct x1} : bool :=
    match x1 with
    | pbeta0 _ =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta0 a)) (Box_pbeta_pbeta0 a) x2
    | pbeta1 _ g =>
        eqb_body (tagB:=pbeta_tag a)
          (fields_tA:=pbeta_fields_t a) (fields_tB:=pbeta_fields_t a)
          (pbeta_fields a)
          (fun x : positive =>
           match x as i return pbeta_fields_t a i -> pbeta_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pbeta_pbeta1 a =>
               match a0 with
               | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_0 |} =>
                   match b with
                   | {| Box_pbeta_pbeta1_0 := Box_pbeta_pbeta1_1 |} =>
                       pgamma Box_pbeta_pbeta1_0 Box_pbeta_pbeta1_1 && true
                   end
               end
           | xH => fun _ : box_pbeta_pbeta0 a => xpredT
           end)
          (t1:=pbeta_tag a (pbeta1 a g)) {| Box_pbeta_pbeta1_0 := g |} x2
    end
  with pgamma (x1 x2 : pgamma a) {struct x1} : bool :=
    match x1 with
    | pgamma0 _ =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a0 b : box_pgamma_pgamma1 a =>
               match a0 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma0 a)) (Box_pgamma_pgamma0 a) x2
    | pgamma1 _ a0 b =>
        eqb_body (tagB:=pgamma_tag a)
          (fields_tA:=pgamma_fields_t a) (fields_tB:=pgamma_fields_t a)
          (pgamma_fields a)
          (fun x : positive =>
           match x as i return pgamma_fields_t a i -> pgamma_fields_t a i -> bool with
           | xI _ => fun _ : unit => xpredT
           | xO _ =>
               fun a1 b0 : box_pgamma_pgamma1 a =>
               match a1 with
               | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_0;
                    Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_1 |} =>
                   match b0 with
                   | {| Box_pgamma_pgamma1_0 := Box_pgamma_pgamma1_2;
                        Box_pgamma_pgamma1_1 := Box_pgamma_pgamma1_3 |} =>
                       [&& palpha Box_pgamma_pgamma1_0 Box_pgamma_pgamma1_2,
                           pbeta Box_pgamma_pgamma1_1 Box_pgamma_pgamma1_3 & true]
                   end
               end
           | xH => fun _ : box_pgamma_pgamma0 a => xpredT
           end)
          (t1:=pgamma_tag a (pgamma1 a a0 b))
          {| Box_pgamma_pgamma1_0 := a0; Box_pgamma_pgamma1_1 := b |} x2
    end
  for pgamma.
  Parameter palpha_eqb_correct : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_correct eqA ->
       forall x : palpha A, eqb_core_defs.eqb_correct_on (palpha_eqb A eqA) x.
  Parameter pbeta_eqb_correct : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_correct eqA ->
       forall x : pbeta A, eqb_core_defs.eqb_correct_on (pbeta_eqb A eqA) x.
  Parameter pgamma_eqb_correct : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_correct eqA ->
       forall x : pgamma A, eqb_core_defs.eqb_correct_on (pgamma_eqb A eqA) x.
  Parameter palpha_eqb_refl : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_reflexive eqA ->
       forall x : palpha A, eqb_core_defs.eqb_refl_on (palpha_eqb A eqA) x.
  Parameter pbeta_eqb_refl : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_reflexive eqA ->
       forall x : pbeta A, eqb_core_defs.eqb_refl_on (pbeta_eqb A eqA) x.
  Parameter pgamma_eqb_refl : forall (A : Type) (eqA : A -> A -> bool),
       eqb_core_defs.eqb_reflexive eqA ->
       forall x : pgamma A, eqb_core_defs.eqb_refl_on (pgamma_eqb A eqA) x.
  Parameter palpha_eqb_OK : forall (A : Type) (eqA : A -> A -> bool),
       (forall x y : A, reflect (x = y) (eqA x y)) ->
       forall x y : palpha A, reflect (x = y) (palpha_eqb A eqA x y).
  Parameter pbeta_eqb_OK : forall (A : Type) (eqA : A -> A -> bool),
       (forall x y : A, reflect (x = y) (eqA x y)) ->
       forall x y : pbeta A, reflect (x = y) (pbeta_eqb A eqA x y).
  Parameter pgamma_eqb_OK : forall (A : Type) (eqA : A -> A -> bool),
       (forall x y : A, reflect (x = y) (eqA x y)) ->
       forall x y : pgamma A, reflect (x = y) (pgamma_eqb A eqA x y).
  Parameter palpha_eqb_OK_sumbool : forall A : Type,
       (forall x y : A, {x = y} + {x <> y}) ->
       forall x y : palpha A, {x = y} + {x <> y}.
  Parameter pbeta_eqb_OK_sumbool : forall A : Type,
       (forall x y : A, {x = y} + {x <> y}) ->
       forall x y : pbeta A, {x = y} + {x <> y}.
  Parameter pgamma_eqb_OK_sumbool : forall A : Type,
       (forall x y : A, {x = y} + {x <> y}) ->
       forall x y : pgamma A, {x = y} + {x <> y}.
End ParametrizedTripleMutualEqbOKExpected.

Module ParametrizedTripleMutualEqbOKFromBeta <: ParametrizedTripleMutualEqbOKExpected.
  Include test_derive_corelib.Mutual.ParametrizedTriple.

  #[only(eqbOK)] derive pbeta.
End ParametrizedTripleMutualEqbOKFromBeta.

(* The parameters of a mutual block are parameters of its translations too,
   whatever their number and kind. *)
Module MutualTwoTypeParameters.
  Inductive duo (A B : Type) : Type :=
  | duo_node (a : A) (b : B) (r : duo_tail)
  with duo_tail (A B : Type) : Type :=
  | duo_end
  | duo_more (r : duo).

  #[only(param1,param1_congr,param1_inhab,param1_trivial,param1_functor,induction,param2)]
    derive duo.

  Check is_duo_node : forall A PA B PB a, PA a -> forall b, PB b ->
    forall r, is_duo_tail A PA B PB r -> is_duo A PA B PB (duo_node A B a b r).
  Check is_duo_functor : forall A PA QA, (forall a, PA a -> QA a) ->
    forall B PB QB, (forall b, PB b -> QB b) ->
    forall x, is_duo A PA B PB x -> is_duo A QA B QB x.
  Check duo_induction : forall A PA B PB
    (P : duo A B -> Type) (Q : duo_tail A B -> Type),
    (forall a, PA a -> forall b, PB b ->
     forall r, is_duo_tail A PA B PB r -> Q r -> P (duo_node A B a b r)) ->
    Q (duo_end A B) ->
    (forall r, is_duo A PA B PB r -> P r -> Q (duo_more A B r)) ->
    forall x, is_duo A PA B PB x -> P x.
  Check duo_tail_R : forall A1 A2 (RA : A1 -> A2 -> Type)
    B1 B2 (RB : B1 -> B2 -> Type), duo_tail A1 B1 -> duo_tail A2 B2 -> Type.
End MutualTwoTypeParameters.

Module MutualValueParameter.
  #[only(param1,param1_congr,param1_inhab,param1_trivial,param1_functor,param2,eqbOK)]
    derive nat.

  Inductive valued (n : nat) : Type :=
  | valued_node (r : valued_tail)
  with valued_tail (n : nat) : Type :=
  | valued_done
  | valued_more (r : valued).

  #[only(param1,param1_congr,param1_inhab,param1_trivial,param1_functor,induction,param2,eqbOK)]
    derive valued.

  Check is_valued_node : forall n Pn r,
    is_valued_tail n Pn r -> is_valued n Pn (valued_node n r).
  Check is_valued_inhab : forall n Pn (x : valued n), is_valued n Pn x.
  Check is_valued_functor : forall n Pn x, is_valued n Pn x -> is_valued n Pn x.
  Check valued_induction : forall n Pn
    (P : valued n -> Type) (Q : valued_tail n -> Type),
    (forall r, is_valued_tail n Pn r -> Q r -> P (valued_node n r)) ->
    Q (valued_done n) ->
    (forall r, is_valued n Pn r -> P r -> Q (valued_more n r)) ->
    forall x, is_valued n Pn x -> P x.
  Check valued_R : forall n1 n2, nat_R n1 n2 -> valued n1 -> valued n2 -> Type.
  Check valued_eqb : forall n m, valued n -> valued m -> bool.
  Check valued_eqb_correct : forall n (x : valued n),
    eqb_core_defs.eqb_correct_on (valued_eqb n n) x.
  Check valued_tail_eqb_refl : forall n (x : valued_tail n),
    eqb_core_defs.eqb_refl_on (valued_tail_eqb n n) x.
  Check valued_tail_eqb_OK : forall n (x y : valued_tail n),
    reflect (x = y) (valued_tail_eqb n n x y).
End MutualValueParameter.

Module MutualMixedParametersEqb.
  #[only(eqbOK)] derive nat.

  Inductive mixed (A : Type) (n : nat) (B : Type) : Type :=
  | mixed_node (a : A) (r : mixed_tail)
  with mixed_tail (A : Type) (n : nat) (B : Type) : Type :=
  | mixed_done (b : B)
  | mixed_more (m : nat) (r : mixed).

  #[only(eqbOK)] derive mixed.

  Check mixed_eqb : forall A, (A -> A -> bool) -> forall n m B, (B -> B -> bool) ->
    mixed A n B -> mixed A m B -> bool.
  Check mixed_tail_eqb_OK : forall A eqA, (forall x y : A, reflect (x = y) (eqA x y)) ->
    forall n B eqB, (forall x y : B, reflect (x = y) (eqB x y)) ->
    forall x y : mixed_tail A n B,
      reflect (x = y) (mixed_tail_eqb A eqA n n B eqB x y).
End MutualMixedParametersEqb.
