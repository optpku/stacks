module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.PullbackAlgebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Partial

/-!
# Étale restriction of relative projective-spectrum maps of algebraic spaces

A relative projective-spectrum map over an algebraic space restricts along a
scheme morphism `g : W ⟶ X` to an open of `Q ×_X W`, a morphism to `P ×_X W`,
and degreewise twist comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProjMap

variable {S : Scheme.{u}} {X P Q : AlgebraicSpace S}
variable {πP : P ⟶ X} {πQ : Q ⟶ X}
variable {𝒜 ℬ : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
variable [𝒜.IsQuasicoherent] [ℬ.IsQuasicoherent]
variable {twistP : ℤ → P.Modules} {twistQ : ℤ → Q.Modules}
variable {φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ}

/-- The open subspace `U(ψ) ×_X W ⊂ Q ×_X W`, realized as the pullback of
`U(ψ) ⟶ Q` along `Q ×_X W ⟶ Q`. -/
def restrictDomain (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) : OpenSubspace (pullback πQ g) where
  X := pullback r.domain.ι (pullback.fst πQ g)
  ι := pullback.snd r.domain.ι (pullback.fst πQ g)
  isOpenImmersion :=
    IsOpenImmersion.pullback_snd r.domain.isOpenImmersion (pullback.fst πQ g)

/-- The restricted morphism `r_ψ|_{U(ψ) ×_X W} : U(ψ) ×_X W ⟶ P ×_X W`. -/
def restrictMap (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    (restrictDomain r g).X ⟶ pullback πP g :=
  pullback.lift
    (pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.map)
    (pullback.snd r.domain.ι (pullback.fst πQ g) ≫ pullback.snd πQ g)
    ((Category.assoc _ _ _).trans
    ((congrArg (fun f ↦ pullback.fst r.domain.ι (pullback.fst πQ g) ≫ f)
        r.map_over_base).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun f ↦ f ≫ πQ)
            (@pullback.condition _ _ _ _ _ r.domain.ι (pullback.fst πQ g) _)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun f ↦
                pullback.snd r.domain.ι (pullback.fst πQ g) ≫ f)
                (@pullback.condition _ _ _ _ _ πQ g _)).trans
              (Category.assoc _ _ _).symm))))))

/-- The degreewise twist comparison `θ_ψ` pulled back to `U(ψ) ×_X W`. -/
def restrictTheta (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) (n : ℤ) :
    (Modules.pullback (restrictMap r g)).obj
        ((Modules.pullback (pullback.fst πP g)).obj (twistP n)) ⟶
      (Modules.pullback (restrictDomain r g).ι).obj
        ((Modules.pullback (pullback.fst πQ g)).obj (twistQ n)) :=
  let fst := pullback.fst r.domain.ι (pullback.fst πQ g)
  let hCart := IsPullback.of_hasPullback r.domain.ι (pullback.fst πQ g)
  (Modules.pullbackCompIso (restrictMap r g) (pullback.fst πP g)).hom.app (twistP n) ≫
    eqToHom
      (congrArg (fun f ↦ (Modules.pullback f).obj (twistP n))
        (pullback.lift_fst
          (fst ≫ r.map)
          (pullback.snd r.domain.ι (pullback.fst πQ g) ≫ pullback.snd πQ g)
          ((Category.assoc _ _ _).trans
            ((congrArg (fun f ↦ pullback.fst r.domain.ι (pullback.fst πQ g) ≫ f)
                r.map_over_base).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (fun f ↦ f ≫ πQ)
                    (@pullback.condition _ _ _ _ _
                      r.domain.ι (pullback.fst πQ g) _)).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (fun f ↦
                        pullback.snd r.domain.ι (pullback.fst πQ g) ≫ f)
                        (@pullback.condition _ _ _ _ _ πQ g _)).trans
                      (Category.assoc _ _ _).symm)))))))) ≫
    (Modules.pullbackCompIso fst r.map).inv.app (twistP n) ≫
    (Modules.pullback fst).map (r.theta n) ≫
    (Modules.pullbackCompIso
          (pullback.snd r.domain.ι (pullback.fst πQ g)) (pullback.fst πQ g) ≪≫
        eqToIso (congrArg Modules.pullback hCart.w.symm) ≪≫
        (Modules.pullbackCompIso fst r.domain.ι).symm).inv.app (twistQ n)

/-- The inclusion of `U(ψ) ×_X W` is the pullback of `U(ψ) ⟶ Q`. -/
theorem restrictDomain_ι (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    (restrictDomain r g).ι = pullback.snd r.domain.ι (pullback.fst πQ g) :=
  rfl

/-- The restricted open is the fibre product of `U(ψ) ⟶ Q` with `Q ×_X W ⟶ Q`. -/
theorem restrictDomain_spec (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    (restrictDomain r g).X =
        pullback r.domain.ι (pullback.fst πQ g) ∧
      (restrictDomain r g).ι = pullback.snd r.domain.ι (pullback.fst πQ g) :=
  ⟨rfl, rfl⟩

/-- The two projections of `U(ψ) ×_X W` agree over `X`. -/
theorem restrictMap_condition (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    (pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.map) ≫ πP =
      (pullback.snd r.domain.ι (pullback.fst πQ g) ≫ pullback.snd πQ g) ≫ g :=
  calc
    (pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.map) ≫ πP =
        pullback.fst r.domain.ι (pullback.fst πQ g) ≫ (r.map ≫ πP) := by
          simp only [Category.assoc]
    _ = pullback.fst r.domain.ι (pullback.fst πQ g) ≫
          (r.domain.ι ≫ πQ) := by rw [r.map_over_base]
    _ = (pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.domain.ι) ≫ πQ := by
          simp only [Category.assoc]
    _ = (pullback.snd r.domain.ι (pullback.fst πQ g) ≫ pullback.fst πQ g) ≫ πQ := by
          rw [@pullback.condition _ _ _ _ _ r.domain.ι (pullback.fst πQ g) _]
    _ = pullback.snd r.domain.ι (pullback.fst πQ g) ≫
          (pullback.fst πQ g ≫ πQ) := by simp only [Category.assoc]
    _ = pullback.snd r.domain.ι (pullback.fst πQ g) ≫
          (pullback.snd πQ g ≫ g) := by
          rw [@pullback.condition _ _ _ _ _ πQ g _]
    _ = (pullback.snd r.domain.ι (pullback.fst πQ g) ≫
          pullback.snd πQ g) ≫ g := by simp only [Category.assoc]

/-- The restricted morphism commutes with the structural morphisms to `W`. -/
theorem restrictMap_over_base (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    restrictMap r g ≫ pullback.snd πP g =
      (restrictDomain r g).ι ≫ pullback.snd πQ g :=
  by
    change pullback.lift _ _ _ ≫ pullback.snd πP g =
      pullback.snd r.domain.ι (pullback.fst πQ g) ≫ pullback.snd πQ g
    exact pullback.lift_snd _ _ _

/-- The first projection of the restricted morphism recovers `r_ψ` on `U(ψ)`. -/
theorem restrictMap_fst (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) :
    restrictMap r g ≫ pullback.fst πP g =
      pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.map :=
  by
    change pullback.lift _ _ _ ≫ pullback.fst πP g =
      pullback.fst r.domain.ι (pullback.fst πQ g) ≫ r.map
    exact pullback.lift_fst _ _ _

/-- The unlifted nonnegative component of a map of quasi-coherent graded
`𝒪_X`-algebras, recovered from the universe-lifted degreewise map along the
degree-piece identifications. -/
def pullbackHomDegree (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    degA.obj n ⟶ degB.obj n :=
  Modules.unliftModuleHom
    ((degA.iso n).hom ≫ φ.hom (Int.ofNat n) ≫ (degB.iso n).inv)

/-- Universe lift of `pullbackHomDegree` recovers the given degreewise map. -/
theorem pullbackHomDegree_spec (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    Modules.liftModuleMap (pullbackHomDegree φ degA degB n) =
      (degA.iso n).hom ≫ φ.hom (Int.ofNat n) ≫ (degB.iso n).inv :=
  by
    change Modules.liftModuleMap (Modules.unliftModuleHom _) = _
    exact Modules.liftModuleMap_unliftModuleHom _

/-- The nonnegative degree-`n` component of `ψ|_W`, as a map of pulled-back
degree pieces on `W`. -/
def pullbackHomOfNat (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    pullbackDegree g degA n ⟶ pullbackDegree g degB n :=
  (Modules.restrictToScheme W).map
    ((Modules.pullback g).map (pullbackHomDegree φ degA degB n))

/-- `pullbackHomOfNat` is restriction of the pulled-back unlifted component. -/
theorem pullbackHomOfNat_eq (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    pullbackHomOfNat φ g degA degB n =
      (Modules.restrictToScheme W).map
        ((Modules.pullback g).map (pullbackHomDegree φ degA degB n)) :=
  rfl


/-- The degreewise components of `ψ|_W`. -/
def pullbackHomObj (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℤ) :
    (pullbackAlgebra g degA).obj n ⟶ (pullbackAlgebra g degB).obj n :=
  match n with
  | Int.ofNat k =>
      eqToHom (pullbackAlgebra_obj_ofNat g degA k).symm ≫
        pullbackHomOfNat φ g degA degB k ≫
        eqToHom (pullbackAlgebra_obj_ofNat g degB k)
  | Int.negSucc k =>
      eqToHom (pullbackAlgebraObj_negSucc g degA k).symm ≫
        (0 : (0 : W.left.Modules) ⟶ (0 : W.left.Modules)) ≫
        eqToHom (pullbackAlgebraObj_negSucc g degB k)

/-- Nonnegative components of `pullbackHomObj` are `pullbackHomOfNat` after the
degree-piece identifications. -/
theorem pullbackHomObj_ofNat (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    pullbackHomObj φ g degA degB (Int.ofNat n) =
      eqToHom (pullbackAlgebra_obj_ofNat g degA n).symm ≫
        pullbackHomOfNat φ g degA degB n ≫
        eqToHom (pullbackAlgebra_obj_ofNat g degB n) :=
  rfl

omit [𝒜.IsQuasicoherent] [ℬ.IsQuasicoherent] in
/-- The restricted homogeneous components preserve the unit and multiplication
of the pulled-back graded algebras. -/
theorem pullbackHom_laws (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) :
    (∀ U : W.left.Opensᵒᵖ,
      (((pullbackHomObj φ g degA degB 0).val.app U).hom)
        ((pullbackAlgebra g degA).one U) = (pullbackAlgebra g degB).one U) ∧
    (∀ (U : W.left.Opensᵒᵖ) (n m : ℤ)
      (a : ((pullbackAlgebra g degA).obj n).val.obj U)
      (b : ((pullbackAlgebra g degA).obj m).val.obj U),
      (((pullbackHomObj φ g degA degB (n + m)).val.app U).hom)
          ((pullbackAlgebra g degA).mul U n m a b) =
        (pullbackAlgebra g degB).mul U n m
          ((((pullbackHomObj φ g degA degB n).val.app U).hom) a)
          ((((pullbackHomObj φ g degA degB m).val.app U).hom) b)) :=
  sorry

/-- The pulled-back graded algebra map `ψ|_W : g^* 𝒜 ⟶ g^* ℬ`. -/
def pullbackHom (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) :
    GradedAlgebraSheaf.Hom.{u, u} (pullbackAlgebra g degA) (pullbackAlgebra g degB) where
  hom := pullbackHomObj φ g degA degB
  map_one := (pullbackHom_laws φ g degA degB).1
  map_mul := (pullbackHom_laws φ g degA degB).2

/-- The degreewise components of `pullbackHom` are `pullbackHomObj`. -/
theorem pullbackHom_apply (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℤ) :
    (pullbackHom φ g degA degB).hom n = pullbackHomObj φ g degA degB n :=
  rfl

/-- On nonnegative degrees, `pullbackHom` is restriction of the pulled-back
unlifted component of `φ`. -/
theorem pullbackHom_spec (φ : GradedAlgebraSheaf.Hom.{u + 1, u} 𝒜 ℬ)
    {W : Over S} (g : ofOver W ⟶ X)
    (degA : DegreePieces 𝒜) (degB : DegreePieces ℬ) (n : ℕ) :
    (pullbackHom φ g degA degB).hom (Int.ofNat n) =
      eqToHom (pullbackAlgebra_obj_ofNat g degA n).symm ≫
        pullbackHomOfNat φ g degA degB n ≫
        eqToHom (pullbackAlgebra_obj_ofNat g degB n) :=
  rfl

set_option maxHeartbeats 800000 in
/-- The restricted degreewise comparison is the pullback of `r.theta n` along
`U(ψ) ×_Q (Q ×_X W) ⟶ U(ψ)`. -/
theorem restrictTheta_spec (r : RelativeProjMap πP πQ 𝒜 ℬ twistP twistQ φ)
    {W : Over S} (g : ofOver W ⟶ X) (n : ℤ) :
    restrictTheta r g n =
      (Modules.pullbackCompIso (restrictMap r g) (pullback.fst πP g)).hom.app
          (twistP n) ≫
        eqToHom
          (congrArg (fun f ↦ (Modules.pullback f).obj (twistP n))
            (restrictMap_fst r g)) ≫
        (Modules.pullbackCompIso
            (pullback.fst r.domain.ι (pullback.fst πQ g)) r.map).inv.app
          (twistP n) ≫
        (Modules.pullback
            (pullback.fst r.domain.ι (pullback.fst πQ g))).map (r.theta n) ≫
        (Modules.pullbackCompIso
              (pullback.snd r.domain.ι (pullback.fst πQ g))
              (pullback.fst πQ g) ≪≫
            eqToIso
              (congrArg Modules.pullback
                (@pullback.condition _ _ _ _ _
                  r.domain.ι (pullback.fst πQ g) _).symm) ≪≫
            (Modules.pullbackCompIso
                (pullback.fst r.domain.ι (pullback.fst πQ g))
                r.domain.ι).symm).inv.app (twistQ n) :=
  by
    dsimp only [restrictDomain]
    apply congrArg₂ (fun a b => a ≫ b)
    · rfl
    · apply congrArg₂ (fun a b => a ≫ b)
      · exact congrArg (fun h => eqToHom h) (Subsingleton.elim _ _)
      · apply congrArg₂ (fun a b => a ≫ b)
        · rfl
        · apply congrArg₂ (fun a b => a ≫ b)
          · rfl
          · apply NatTrans.congr_app
            apply congrArg Iso.inv
            apply congrArg₂ Iso.trans
            · rfl
            · apply congrArg₂ Iso.trans
              · exact congrArg (fun h => eqToIso h) (Subsingleton.elim _ _)
              · rfl

end AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
