module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Exactness
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian

/-!
# Local exactness and weak sheafification

The local condition is imposed on sections of an actual short complex of
abelian presheaves. No choice of a sheafification model is part of the API.
All sheafified objects and maps below are those of `presheafToSheaf`, and the
comparison with the original complex is its adjunction unit.

The exactness bridge remains a named proof obligation. The epimorphism
interfaces and the construction of the sheafified short complex are proved
using only the unit and the universal property of weak sheafification.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheafification.LocalExactness

open Opposite Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Every section in the kernel is locally in the image. The reverse inclusion
is already supplied by the zero composite of the short complex. -/
def IsLocallyExact (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) : Prop :=
  ∀ (U : C) (s : S.X₂.obj (op U)), S.g.app (op U) s = 0 →
    Presheaf.imageSieve S.f s ∈ J U

/-- Local surjectivity cancels maps into a sheaf, without asserting that it is
an epimorphism in the category of presheaves. -/
theorem cancel_into_sheaf {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective J f] (T : Sheaf J AddCommGrpCat.{w})
    (a b : Q ⟶ T.obj) (h : f ≫ a = f ≫ b) : a = b := by
  let T' := (sheafCompose J (forget AddCommGrpCat.{w})).obj T
  apply (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type w)).obj
    (forget AddCommGrpCat) |>.map_injective
  ext U s
  apply (((isSheaf_iff_isSheaf_of_type J _).1 T'.property).isSeparated _
    (Presheaf.imageSieve_mem J f s)).ext
  rintro V i ⟨t, ht⟩
  change T.obj.map i.op (a.app U s) = T.obj.map i.op (b.app U s)
  have ha := ConcreteCategory.congr_hom (a.naturality i.op) s
  have hb := ConcreteCategory.congr_hom (b.naturality i.op) s
  dsimp at ha hb
  rw [← ha, ← hb, ← ht]
  exact ConcreteCategory.congr_hom (congr_app h (op V)) t

/-- A locally surjective map of sheaves is epi. This needs no sheafification. -/
theorem epi_of_locallySurjective {P Q : Sheaf J AddCommGrpCat.{w}} (f : P ⟶ Q)
    [Sheaf.IsLocallySurjective f] : Epi f :=
  Sheaf.epi_of_isLocallySurjective f

/-- The pointwise kernel, in the original coefficient universe. Its sections
are actual sections annihilated by `g`, rather than a chosen kernel object. -/
def kernelPresheaf {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (g : P ⟶ Q) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (g.app U).hom.ker
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨P.map i s.1, by
        change g.app V (P.map i s.1) = 0
        have hn := ConcreteCategory.congr_hom (g.naturality i) s.1
        dsimp at hn
        rw [hn]
        exact (congrArg (Q.map i) s.2).trans (map_zero (Q.map i).hom)⟩
      map_zero' := by apply Subtype.ext; exact map_zero (P.map i).hom
      map_add' := by intros; apply Subtype.ext; exact map_add (P.map i).hom _ _ }
  map_id U := by ext s; exact ConcreteCategory.congr_hom (P.map_id U) s.1
  map_comp i j := by ext s; exact ConcreteCategory.congr_hom (P.map_comp i j) s.1

/-- Inclusion of the explicit kernel into the middle presheaf. -/
def kernelInclusion {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (g : P ⟶ Q) :
    kernelPresheaf g ⟶ P where
  app U := AddCommGrpCat.ofHom (g.app U).hom.ker.subtype

@[reassoc (attr := simp)]
theorem kernelInclusion_comp {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (g : P ⟶ Q) :
    kernelInclusion g ≫ g = 0 := by
  ext U s
  exact s.2

/-- The explicit pointwise kernel satisfies the categorical kernel universal
property, without choosing an object via an existence theorem. -/
def kernelIsLimit {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (g : P ⟶ Q) :
    IsLimit (KernelFork.ofι (kernelInclusion g) (kernelInclusion_comp g)) :=
  KernelFork.IsLimit.ofι _ _
    (fun k hk =>
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := fun s => ⟨k.app U s,
              ConcreteCategory.congr_hom (congr_app hk U) s⟩
            map_zero' := by apply Subtype.ext; exact map_zero (k.app U).hom
            map_add' := by intros; apply Subtype.ext; exact map_add (k.app U).hom _ _ }
        naturality := by
          intro U V i
          ext s
          apply Subtype.ext
          exact ConcreteCategory.congr_hom (k.naturality i) s })
    (by intros; rfl)
    (by
      intro T k hk m hm
      ext U s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (congr_app hm U) s)

/-- The first differential, with its codomain restricted to the kernel of the
second. The zero composite of the given short complex supplies membership. -/
def toKernel (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    S.X₁ ⟶ kernelPresheaf S.g where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨S.f.app U s, by
        exact ConcreteCategory.congr_hom (congr_app S.zero U) s⟩
      map_zero' := by apply Subtype.ext; exact map_zero (S.f.app U).hom
      map_add' := by intros; apply Subtype.ext; exact map_add (S.f.app U).hom _ _ }
  naturality U V i := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (S.f.naturality i) s

@[reassoc (attr := simp)]
theorem toKernel_inclusion (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    toKernel S ≫ kernelInclusion S.g = S.f := by
  ext U s
  rfl

/-- Local kernel=image is precisely local surjectivity onto the explicit
kernel. This reduction uses neither sheafification nor a universe bound. -/
theorem isLocallyExact_iff_toKernel (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    IsLocallyExact J S ↔ Presheaf.IsLocallySurjective J (toKernel S) := by
  constructor
  · intro h
    constructor
    intro U s
    apply J.superset_covering _ (h U s.1 s.2)
    rintro V i ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  · intro h U s hs
    letI := h
    apply J.superset_covering _
      (Presheaf.imageSieve_mem J (toKernel S) (⟨s, hs⟩ : (kernelPresheaf S.g).obj (op U)))
    rintro V i ⟨t, ht⟩
    exact ⟨t, congrArg Subtype.val ht⟩

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Local surjectivity of a presheaf map makes its image under the selected
left adjoint epi. Cancellation is tested after precomposition with the unit. -/
theorem epi_map_of_locallySurjective {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective J f] :
    Epi ((presheafToSheaf J AddCommGrpCat).map f) where
  left_cancellation {T} a b h := by
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ T.property
    apply cancel_into_sheaf J f T
    calc
      f ≫ (toSheafify J Q ≫ a.hom) =
          toSheafify J P ≫ (sheafifyMap J f ≫ a.hom) := by
            rw [← Category.assoc, toSheafify_naturality, Category.assoc]
      _ = toSheafify J P ≫ (sheafifyMap J f ≫ b.hom) := by
            rw [show sheafifyMap J f ≫ a.hom = sheafifyMap J f ≫ b.hom from
              congrArg (fun k => k.hom) h]
      _ = f ≫ (toSheafify J Q ≫ b.hom) := by
            rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]

/-- The local exactness hypothesis already makes the sheafified map onto
the sheafification of the explicit kernel epi. Identifying this target with
the kernel after sheafification is a separate, still outstanding step. -/
theorem epi_map_toKernel_of_isLocallyExact
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) (hS : IsLocallyExact J S) :
    Epi ((presheafToSheaf J AddCommGrpCat).map (toKernel S)) := by
  letI := (isLocallyExact_iff_toKernel J S).1 hS
  exact epi_map_of_locallySurjective J (toKernel S)

/-- Weak sheafification sends a zero composite to zero; the proof uses the
universal property, so no unproved left exactness instance is needed. -/
theorem map_comp_eq_zero (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    (presheafToSheaf J AddCommGrpCat).map S.f ≫
      (presheafToSheaf J AddCommGrpCat).map S.g = 0 := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ ((presheafToSheaf J AddCommGrpCat).obj S.X₃).property
  change toSheafify J S.X₁ ≫ (sheafifyMap J S.f ≫ sheafifyMap J S.g) = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    ← toSheafify_naturality, ← Category.assoc, S.zero]
  simp

/-- The actual short complex obtained from the selected weak sheafification.
Only the zero-composite proof is supplied explicitly. -/
noncomputable def sheafified (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
  ShortComplex.mk ((presheafToSheaf J AddCommGrpCat).map S.f)
    ((presheafToSheaf J AddCommGrpCat).map S.g) (map_comp_eq_zero J S)

/-- The comparison of the original complex with the underlying sheafified
complex consists of the chosen adjunction units. -/
theorem unit_f (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    S.f ≫ toSheafify J S.X₂ = toSheafify J S.X₁ ≫ (sheafified J S).f.hom :=
  toSheafify_naturality J S.f

theorem unit_g (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    S.g ≫ toSheafify J S.X₃ = toSheafify J S.X₂ ≫ (sheafified J S).g.hom :=
  toSheafify_naturality J S.g

set_option backward.isDefEq.respectTransparency false in
/-- An actual sheaf cycle is locally represented by a presheaf section. Local
injectivity of the unit on the third term makes its boundary locally zero;
the original local exactness then supplies a primitive on a further cover. -/
theorem isSectionwiseLocallyExact_sheafified_of_unit_isLocallyInjective
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}))
    [Presheaf.IsLocallyInjective J (toSheafify J S.X₃)]
    (hS : IsLocallyExact J S) : (sheafified J S).IsSectionwiseLocallyExact := by
  letI := J.abelian_toSheafify_isLocallySurjective S.X₂
  intro U s hs
  have hcover : Presheaf.imageSieve (sheafified J S).f.hom s ∈ J U := by
    apply J.transitive (Presheaf.imageSieve_mem J (toSheafify J S.X₂) s)
    intro V f hf
    obtain ⟨a, ha⟩ := hf
    have hga : (toSheafify J S.X₃).app (op V) (S.g.app (op V) a) = 0 := by
      calc
        _ = (sheafified J S).g.hom.app (op V)
            ((toSheafify J S.X₂).app (op V) a) :=
          ConcreteCategory.congr_hom (congr_app (unit_g J S) (op V)) a
        _ = (sheafified J S).g.hom.app (op V)
            ((sheafified J S).X₂.obj.map f.op s) := congrArg _ ha
        _ = (sheafified J S).X₃.obj.map f.op
            ((sheafified J S).g.hom.app (op U) s) :=
          NatTrans.naturality_apply (sheafified J S).g.hom f.op s
        _ = 0 := by rw [hs]; exact map_zero _
    have hzero := Presheaf.equalizerSieve_mem J (toSheafify J S.X₃)
      (S.g.app (op V) a) 0 (by simpa only [map_zero] using hga)
    apply J.transitive hzero
    intro W i hi
    have hai : S.g.app (op W) (S.X₂.map i.op a) = 0 := by
      rw [NatTrans.naturality_apply S.g i.op a]
      exact hi.trans (map_zero _)
    apply J.superset_covering _ (hS W (S.X₂.map i.op a) hai)
    intro Z k hk
    obtain ⟨t, ht⟩ := hk
    refine ⟨(toSheafify J S.X₁).app (op Z) t, ?_⟩
    change (sheafified J S).f.hom.app (op Z)
      ((toSheafify J S.X₁).app (op Z) t) =
        (sheafified J S).X₂.obj.map ((k ≫ i) ≫ f).op s
    calc
      _ = (toSheafify J S.X₂).app (op Z) (S.f.app (op Z) t) :=
        (ConcreteCategory.congr_hom (congr_app (unit_f J S) (op Z)) t).symm
      _ = (toSheafify J S.X₂).app (op Z) (S.X₂.map k.op (S.X₂.map i.op a)) :=
        congrArg _ ht
      _ = (sheafified J S).X₂.obj.map k.op
          ((sheafified J S).X₂.obj.map i.op ((toSheafify J S.X₂).app (op V) a)) := by
        rw [NatTrans.naturality_apply (toSheafify J S.X₂) k.op,
          NatTrans.naturality_apply (toSheafify J S.X₂) i.op]
        rfl
      _ = (sheafified J S).X₂.obj.map k.op
          ((sheafified J S).X₂.obj.map i.op ((sheafified J S).X₂.obj.map f.op s)) := by
        rw [ha]
        rfl
      _ = _ := by simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  refine ⟨⟨Presheaf.imageSieve (sheafified J S).f.hom s, hcover⟩, ?_⟩
  intro I
  exact I.hf

/-- Local exactness descends through weak sheafification once the canonical
unit detects local equality on the third term. No homology hypothesis is added. -/
theorem exact_sheafified_of_isLocallyExact_of_unit_isLocallyInjective
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}))
    [Presheaf.IsLocallyInjective J (toSheafify J S.X₃)]
    (hS : IsLocallyExact J S) : (sheafified J S).Exact :=
  ShortComplex.exact_of_isSectionwiseLocallyExact_weak _
    (isSectionwiseLocallyExact_sheafified_of_unit_isLocallyInjective J S hS)

/-- Detection of local equivalences supplies local injectivity of the canonical
unit in any coefficient universe. This proved descent does not use the
unconditional exactness proof obligation below. -/
theorem exact_sheafified_of_isLocallyExact_of_WEqualsLocallyBijective
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}))
    (hS : IsLocallyExact J S) : (sheafified J S).Exact := by
  exact exact_sheafified_of_isLocallyExact_of_unit_isLocallyInjective J S hS

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- In the site-sized coefficient universe, the canonical unit is locally
injective by the concrete sheafification theorem, so the descent has no extra premise. -/
theorem exact_sheafified_of_isLocallyExact_siteSized
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}))
    (hS : IsLocallyExact J S) : (sheafified J S).Exact := by
  letI := Presheaf.isLocallyInjective_toSheafify' J S.X₃
  exact exact_sheafified_of_isLocallyExact_of_unit_isLocallyInjective J S hS

/-- Local kernel=image implies exactness after the chosen weak sheafification.
This is the remaining proof obligation: no finite-limit preservation or
additional sheafification model is assumed by the statement. -/
theorem exact_sheafified_of_isLocallyExact
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) (hS : IsLocallyExact J S) :
    (sheafified J S).Exact := by
  sorry

end CategoryTheory.Sheafification.LocalExactness
