(** Full categories on embeddings, and the factorization of a functor
    through a full category that covers its object map up to paths. *)
Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics SigT HSet Equiv Contractible
  Replacement.
From Bonak.Category Require Import Category Full FullyFaithful.
Set Primitive Projections.
Set Universe Polymorphism.
Unset Keyed Unification.

(** The isomorphism of a path in a full category is the one of its image
    in the ambient category. *)
Lemma fullIdToIso {C: Category} {A: Type} (o: A -> C.(CObj)) {a b: A} (p: a = b):
  fullIso o (idToIso (C := fullCategory C o) p) = idToIso (f_equal o p).
Proof. destruct p. apply isoEq. now reflexivity. Qed.

Lemma fullIsoInj {C: Category} {A: Type} (o: A -> C.(CObj)) {a b: A}
  (i j: Iso (fullCategory C o) a b) (e: fullIso o i = fullIso o j): i = j.
Proof.
  apply isoEq. now exact (f_equal (fun k: Iso C (o a) (o b) => k.(isoHom)) e).
Qed.

(** The full category on an embedding into the objects of a univalent
    category is univalent. *)
Definition embeddingCategoryUnivalence (C: Category) (u: IsUnivCategory C)
  {A: Type} (o: A -> C.(CObj)) (e: IsEmbedding o):
  IsUnivCategory (fullCategory C o).
Proof.
  apply categoryUnivalenceFromTotal. intro a.
  pose (E := fun b => {| eqvFun := @f_equal _ _ o a b; eqvIsEquiv := e a b |}).
  pose (enc := fun z: {b: A &T Iso (fullCategory C o) a b} =>
    (z.1; invEq (E z.1) (categoryIsoPath u (fullIso o z.2))): {b: A &T a = b}).
  pose (dec := fun z: {b: A &T a = b} =>
    (z.1; idToIso (C := fullCategory C o) z.2):
      {b: A &T Iso (fullCategory C o) a b}).
  refine (retractContr enc dec _ _).
  - intros [b i]. refine (eq_existT_curried eq_refl _). cbn.
    apply (fullIsoInj o). rewrite fullIdToIso.
    refine (eq_trans (f_equal (idToIso (C := C))
      (secEq (E b) (categoryIsoPath u (fullIso o i)))) _).
    now exact (secEq (idToIsoEquiv u (o a) (o b)) (fullIso o i)).
  - exists (a; eq_refl). intros [b p]. now destruct p.
Defined.

(** Change the endpoints of an arrow along paths of objects. *)
Definition moveHom {C: Category} {x x' y y': C.(CObj)} (p: x' = x) (q: y' = y)
  (f: C.(CHom) x y): C.(CHom) x' y'.
Proof. destruct p, q. now exact f. Defined.

Lemma moveHomId {C: Category} {x x': C.(CObj)} (p: x' = x):
  moveHom p p (C.(cid) x) = C.(cid) x'.
Proof. now destruct p. Qed.

Lemma moveHomComp {C: Category} {x x' y y' z z': C.(CObj)}
  (p: x' = x) (q: y' = y) (r: z' = z) (f: C.(CHom) x y) (g: C.(CHom) y z):
  moveHom p r (f ⨟ g) = moveHom p q f ⨟ moveHom q r g.
Proof. now destruct p, q, r. Qed.

Definition moveHomEquiv {C: Category} {x x' y y': C.(CObj)}
  (p: x' = x) (q: y' = y): IsEquiv (@moveHom C x x' y y' p q).
Proof. destruct p, q. now exact idEquiv.(eqvIsEquiv). Defined.

Section Factor.
Context {C D: Category} (F: Functor C D) {A: Type} (o: A -> D.(CObj))
  (u: C.(CObj) -> A) (r: forall a, o (u a) = F.(fobj) a).

(** The object map [u] with the arrows of [F], read at the objects
    [o (u a)]. *)
Definition factorFunctor: Functor C (fullCategory D o).
Proof.
  refine {| fobj := u: C.(CObj) -> (fullCategory D o).(CObj);
    fhom a b f := moveHom (r a) (r b) (F.(fhom) f); fid := _; fcomp := _ |}.
  - intro a.
    now exact (f_equal (moveHom (r a) (r a)) (F.(fid) a) • moveHomId (r a)).
  - intros a b c f g.
    now exact (f_equal (moveHom (r a) (r c)) (F.(fcomp) f g)
      • moveHomComp (r a) (r b) (r c) (F.(fhom) f) (F.(fhom) g)).
Defined.

Definition factorFullyFaithful (h: FullyFaithful F): FullyFaithful factorFunctor :=
  fun a b => (compEquiv (ffEquiv F h a b)
    {| eqvFun := moveHom (r a) (r b);
       eqvIsEquiv := moveHomEquiv (r a) (r b) |}).(eqvIsEquiv).
End Factor.
