import OMAStatements.S_mo_409691

open CategoryTheory OMA.S_mo_409691
open Functor

private noncomputable def comparisonIso {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    (T : C ⥤ D) {F G : D ⥤ E} (τ : F ⟶ G)
    (h : ∀ X, IsIso (τ.app (T.obj X))) : T ⋙ F ≅ T ⋙ G :=
  NatIso.ofComponents (fun X => asIso (τ.app (T.obj X))) (fun u => τ.naturality (T.map u))

/-- The adapted replacement followed by localization is itself a localization. -/
theorem OMA.solution : type_of% @OMA.S_mo_409691.main := by
  intro A B _ _ _ _ _ _ F G H _ _ _ _ _ _ e RF LG LH f g h _ _ _ T r hf hg hgf hfh
  let Q := T ⋙ DerivedCategory.Q
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  haveI : Q.IsLocalization W := Functor.IsLocalization.of_iso W r.symm
  let eCx : cx G ⋙ cx F ≅ cx F ⋙ cx H := NatIso.mapHomologicalComplex e _
  have comparison : Q ⋙ LG ⋙ RF ≅ Q ⋙ RF ⋙ LH :=
    isoWhiskerRight (comparisonIso T g hg) RF ≪≫
      (comparisonIso (T ⋙ cx G) f hgf).symm ≪≫
      isoWhiskerLeft T (isoWhiskerRight eCx DerivedCategory.Q) ≪≫
      (comparisonIso (T ⋙ cx F) h hfh).symm ≪≫
      isoWhiskerRight (comparisonIso T f hf) LH
  exact ⟨Localization.liftNatIso Q W _ _ _ _ comparison⟩
