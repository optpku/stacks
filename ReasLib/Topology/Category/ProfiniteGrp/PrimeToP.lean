module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import ReasLib.Topology.Algebra.OpenNormalSubgroup

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ProfiniteGrp

set_option backward.isDefEq.respectTransparency false

/-- Open normal subgroups whose finite quotients have order coprime to `p`. -/
def primeToPOpenNormal (G : ProfiniteGrp.{u}) (p : ℕ) :
    ObjectProperty (OpenNormalSubgroup G) :=
  fun N => p.Coprime (Nat.card (G ⧸ N.toSubgroup))

/-- The diagram of finite prime-to-`p` quotients of a profinite group, viewed in `ProfiniteGrp`. -/
def primeToPQuotientDiagram (G : ProfiniteGrp.{u}) (p : ℕ) :
    (primeToPOpenNormal G p).FullSubcategory ⥤ ProfiniteGrp.{u} :=
  (primeToPOpenNormal G p).ι ⋙ diagram G

/-- Objects of the prime-to-`p` quotient diagram are the corresponding finite quotients of `G`. -/
theorem primeToPQuotientDiagram_obj (G : ProfiniteGrp.{u}) (p : ℕ)
    (N : (primeToPOpenNormal G p).FullSubcategory) :
    (primeToPQuotientDiagram G p).obj N = (diagram G).obj N.obj := rfl

/-- Membership in the prime-to-`p` open-normal predicate is coprimeness of the quotient order. -/
theorem mem_primeToPOpenNormal (G : ProfiniteGrp.{u}) (p : ℕ) (N : OpenNormalSubgroup G) :
    primeToPOpenNormal G p N ↔ p.Coprime (Nat.card (G ⧸ N.toSubgroup)) := Iff.rfl

/-- The maximal prime-to-`p` quotient of a profinite group. -/
abbrev primeToPQuotient (G : ProfiniteGrp.{u}) (p : ℕ) : ProfiniteGrp.{u} :=
  CategoryTheory.Limits.limit (primeToPQuotientDiagram G p)

/-- The canonical projection from the maximal prime-to-`p` quotient onto a coprime finite quotient. -/
def primeToPQuotient.π (G : ProfiniteGrp.{u}) (p : ℕ)
    (N : (primeToPOpenNormal G p).FullSubcategory) :
    primeToPQuotient G p ⟶ (primeToPQuotientDiagram G p).obj N :=
  CategoryTheory.Limits.limit.π (primeToPQuotientDiagram G p) N

/-- Pullback of a prime-to-`p` open normal subgroup along a morphism of profinite groups. -/
def primeToPOpenNormal.preimage {G H : ProfiniteGrp.{u}} (p : ℕ) (φ : G ⟶ H)
    (N : (primeToPOpenNormal H p).FullSubcategory) :
    (primeToPOpenNormal G p).FullSubcategory :=
  ⟨N.obj.comap φ.hom φ.hom.continuous, by
    change p.Coprime (Nat.card (G ⧸ N.obj.toSubgroup.comap φ.hom.toMonoidHom))
    let f := QuotientGroup.map (N.obj.toSubgroup.comap φ.hom.toMonoidHom)
      N.obj.toSubgroup φ.hom.toMonoidHom le_rfl
    apply N.property.coprime_dvd_right (Subgroup.card_dvd_of_injective f ?_)
    intro a b h
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        apply QuotientGroup.eq.mpr
        change φ.hom.toMonoidHom (a⁻¹ * b) ∈ N.obj.toSubgroup
        simpa only [map_mul, map_inv] using (QuotientGroup.eq.mp h)⟩

/-- The finite quotient map induced by a morphism of profinite groups on a comap of an open
normal subgroup. -/
def quotientMapOfComap {G H : ProfiniteGrp.{u}} (φ : G ⟶ H) (N : OpenNormalSubgroup H) :
    (diagram G).obj (N.comap φ.hom φ.hom.continuous) ⟶ (diagram H).obj N :=
  (forget₂ FiniteGrp ProfiniteGrp).map (FiniteGrp.ofHom (MonoidHom.mk'
    (Quotient.lift (fun g : G => (QuotientGroup.mk (φ.hom g) : H ⧸ N.toSubgroup)) (by
      intro a b h
      apply QuotientGroup.eq.mpr
      have h' := QuotientGroup.leftRel_apply.mp h
      change φ.hom.toMonoidHom (a⁻¹ * b) ∈ N.toSubgroup at h'
      simpa only [map_mul, map_inv, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_coe] using h'))
    (by
      intro a b
      induction a using Quotient.inductionOn with | h a =>
        induction b using Quotient.inductionOn with | h b =>
          exact congrArg QuotientGroup.mk (φ.hom.map_mul a b))))

/-- A continuous homomorphism of profinite groups induces a morphism of maximal prime-to-`p`
quotients. -/
def primeToPQuotientMap {G H : ProfiniteGrp.{u}} (p : ℕ) (φ : G ⟶ H) :
    primeToPQuotient G p ⟶ primeToPQuotient H p :=
  CategoryTheory.Limits.limit.lift (primeToPQuotientDiagram H p)
    { pt := primeToPQuotient G p
      π :=
        { app := fun N =>
            (primeToPQuotient.π G p (primeToPOpenNormal.preimage p φ N) ≫
              quotientMapOfComap φ N.obj :
              primeToPQuotient G p ⟶ (primeToPQuotientDiagram H p).obj N)
          naturality := by
            intro N M f
            let f' : primeToPOpenNormal.preimage p φ N ⟶
                primeToPOpenNormal.preimage p φ M :=
              ObjectProperty.homMk (homOfLE
                (OpenNormalSubgroup.comap_mono _ _ (leOfHom f.hom)))
            have sq : quotientMapOfComap φ N.obj ≫ (diagram H).map f.hom =
                (diagram G).map f'.hom ≫ quotientMapOfComap φ M.obj := by
              apply ConcreteCategory.hom_ext
              intro x
              induction x using Quotient.inductionOn with | h x => rfl
            dsimp only [primeToPQuotientDiagram, primeToPQuotient.π,
              Functor.comp_map, ObjectProperty.ι_map]
            change 𝟙 _ ≫ _ = _ ≫ _
            rw [Category.id_comp, Category.assoc, sq, ← Category.assoc]
            exact congrArg (fun k => k ≫ quotientMapOfComap φ M.obj)
              (limit.w (primeToPQuotientDiagram G p) f').symm } }

/-- The induced prime-to-`p` quotient map of the identity is the identity. -/
theorem primeToPQuotientMap_id (G : ProfiniteGrp.{u}) (p : ℕ) :
    primeToPQuotientMap p (𝟙 G) = 𝟙 (primeToPQuotient G p) := by
  apply limit.hom_ext
  intro N
  change limit.lift _ _ ≫ limit.π _ N = _
  rw [limit.lift_π, Category.id_comp]
  have hq : quotientMapOfComap (𝟙 G) N.obj = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with | h x => rfl
  change primeToPQuotient.π G p (primeToPOpenNormal.preimage p (𝟙 G) N) ≫
    quotientMapOfComap (𝟙 G) N.obj = primeToPQuotient.π G p N
  exact (congrArg (fun k =>
    primeToPQuotient.π G p (primeToPOpenNormal.preimage p (𝟙 G) N) ≫ k) hq).trans
      (Category.comp_id _)

/-- The induced prime-to-`p` quotient map preserves composition. -/
theorem primeToPQuotientMap_comp {G H K : ProfiniteGrp.{u}} (p : ℕ) (φ : G ⟶ H) (ψ : H ⟶ K) :
    primeToPQuotientMap p (φ ≫ ψ) =
      primeToPQuotientMap p φ ≫ primeToPQuotientMap p ψ := by
  apply limit.hom_ext
  intro N
  dsimp only [primeToPQuotientMap, primeToPQuotient.π]
  rw [Category.assoc, limit.lift_π, limit.lift_π]
  dsimp only
  rw [← Category.assoc, limit.lift_π]
  dsimp only
  rw [Category.assoc]
  have hq : quotientMapOfComap (φ ≫ ψ) N.obj =
      quotientMapOfComap φ (primeToPOpenNormal.preimage p ψ N).obj ≫
        quotientMapOfComap ψ N.obj := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with | h x => rfl
  exact congrArg (fun k =>
    primeToPQuotient.π G p (primeToPOpenNormal.preimage p (φ ≫ ψ) N) ≫ k) hq

/-- Applying `primeToPQuotientMap` at a coprime finite quotient recovers the induced finite
quotient map. -/
theorem primeToPQuotientMap_π {G H : ProfiniteGrp.{u}} (p : ℕ) (φ : G ⟶ H)
    (N : (primeToPOpenNormal H p).FullSubcategory) :
    primeToPQuotientMap p φ ≫ primeToPQuotient.π H p N =
      primeToPQuotient.π G p (primeToPOpenNormal.preimage p φ N) ≫
        quotientMapOfComap φ N.obj := by
  exact limit.lift_π _ N

end ProfiniteGrp
