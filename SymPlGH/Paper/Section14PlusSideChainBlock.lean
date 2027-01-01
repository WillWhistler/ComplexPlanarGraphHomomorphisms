module

public import SymPlGH.Paper.Section14PlusSideChainHyp

/-!
# The reader of a block of the chain of a side (proof of Lemma 14.36, with Lemma 14.43)

A block of the chain of a side (`rotBlockE`) with the legs of the node (a reader at the source of the inclusion,
identities elsewhere) is the reader of the dual current `N^∨` at the source of the inclusion followed by the block at
the valuation with no code, when the inclusion and the adjoint carry the list `1` or nothing (`cblock_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {d : ℕ} {Dt : PTData P.R.signature d}

theorem crossRight_varCount (s c : Bool) (q : ℕ × Bool) : CExpr.varCount (Cat.crossRight ws s c [q]) = 0 := rfl

theorem crossDualExpr_varCount (s : Bool) (q : ℕ × Bool) : CExpr.varCount (crossDualExpr Cat ws s [q]) = 0 := rfl

theorem readsAt_varCount_id {i ja : ℕ} (hlegs : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false))
    (hja : ¬ ja < 2) : ∀ (off : ℕ) (w : Word), CExpr.varCount (Cat.readsAt ws (leg i ja) off w) = 0
  | _, [] => rfl
  | off, a :: w => by
      show CExpr.varCount (leg i ja off a) + CExpr.varCount (Cat.readsAt ws (leg i ja) (off + 1) w) = 0
      rw [readsAt_varCount_id hlegs hja (off + 1) w, hlegs]
      simp [hja, CExpr.varCount]

/-- **The reader of a block of the chain**: the block at a valuation giving the inclusion and the adjoint codes alike to
none is the reader of the dual current at the source of the inclusion, with the code of its key, followed by the
block at the valuation with no code. -/
theorem cblock_law {i ji ja : ℕ} (hlegs : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false))
    (hji : ji < 2) (hja : ¬ ja < 2) {s : Bool} {k k' : Fin P.R.signature.coupons} {c c' : Letter} {q : ℕ × Bool}
    {A : ℕ} (hc : Cat.wl c = [(A, true)]) {α : PlusVarKey → Option (Fin d)} {κ ι ι' : PlusVarKey}
    (hoc : (occC (Dt := Dt) k (α ι)).Alike (occC (Dt := Dt) k none))
    (hoc' : (occC (Dt := Dt) k' (α ι')).Alike (occC (Dt := Dt) k' none))
    {u v u₀ v₀ : List (Fin P.R.letters)} {y : CodedE Dt u v} {y₀ : CodedE Dt u₀ v₀}
    (h : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (rotBlockE Cat ws s
      (occPiece Cat ws leg i ji k (Cat.wl c) (colourPair Cat s))
      (occPiece Cat ws leg i ja k' (colourPair Cat s) (Cat.wl c')) q) α [κ, ι, ι'] y)
    (h₀ : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (rotBlockE Cat ws s
      (occPiece Cat ws leg i ji k (Cat.wl c) (colourPair Cat s))
      (occPiece Cat ws leg i ja k' (colourPair Cat s) (Cat.wl c')) q) (fun _ => none) [κ, ι, ι'] y₀) :
    ∃ (W V : List (Fin P.R.letters)) (Z : CodedE Dt ([P.X.letterOf (A, true)] ++ W) V),
      y.Alike (((rdC (P.X.letterOf (A, true)) (α κ)).tensor (idW W)).comp Z) ∧ Z.Alike y₀ := by
  simp only [rotBlockE, occPiece, PlusCatalogue.wrapOcc, hc, colourPair, PlusCatalogue.readsAt, hlegs, hji, hja,
    true_and, and_true, and_false, List.length_cons, List.length_nil, ↓reduceIte, one_ne_zero,
    OfNat.ofNat_ne_zero, false_and, Nat.reduceAdd] at h h₀
  obtain ⟨_, _, _, yA, yR, hA, hR, e1⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ α ([κ, ι] ++ [ι']) y from h).comp_inv rfl
  obtain ⟨_, _, _, _, yI, yP, hI, hP, e2⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ α ([κ, ι] ++ []) yA from hA).tensor_inv rfl
  obtain ⟨_, uO, _, yD, yO, hD, hO, e3⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ α ([κ] ++ [ι]) yI from hI).comp_inv rfl
  obtain ⟨_, _, _, _, yRd, yE, hRd, hE, e4⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ α ([κ] ++ []) yD from hD).tensor_inv rfl
  obtain ⟨κ1, hκ1, eRd⟩ := hRd.read_inv
  rw [← List.singleton_inj.mp hκ1] at eRd
  have eE := hE.identity_inv.2
  have eP := (codesA_idPorts_inv Cat ws hP).2
  have eD := e4.trans (Alike.tensor eRd eE)
  have hZ : uO ++ (Cat.pws ws [q]).map P.X.letterOf = [P.X.letterOf (A, true)] ++
      ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map P.X.letterOf ++
        (Cat.pws ws [q]).map P.X.letterOf) := by
    rw [eD.2.1]
    simp
  have hW := (e2.trans (Alike.tensor e3 eP)).2.1
  have eY : y.Alike (((rdC (P.X.letterOf (A, true)) (α κ)).tensor
      (idW ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map P.X.letterOf ++
        (Cat.pws ws [q]).map P.X.letterOf))).comp
      (((yO.tensor (idW ((Cat.pws ws [q]).map P.X.letterOf))).comp (yR.cast hW rfl)).cast hZ rfl)) := by
    refine e1.trans ((Alike.comp (e2.trans (Alike.tensor e3 eP)) (alike_cast hW rfl yR).symm).trans ?_)
    refine (Alike.comp (alike_tensor_comp_id _ _) (Alike.refl _)).trans ((alike_comp_assoc _ _ _).trans ?_)
    refine Alike.comp ?_ (alike_cast _ _ _).symm
    exact (Alike.tensor eD (Alike.refl _)).trans ((alike_tensor_assoc _ _ _).trans
      (Alike.tensor (Alike.refl _) (alike_idW_tensor_idW _ _)))
  obtain ⟨_, _, _, yA₀, yR₀, hA₀, hR₀, e1₀⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ (fun _ => none) ([κ, ι] ++ [ι']) y₀ from h₀).comp_inv rfl
  obtain ⟨_, _, _, _, yI₀, yP₀, hI₀, hP₀, e2₀⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ (fun _ => none) ([κ, ι] ++ []) yA₀ from hA₀).tensor_inv rfl
  obtain ⟨_, uO₀, _, yD₀, yO₀, hD₀, hO₀, e3₀⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ (fun _ => none) ([κ] ++ [ι]) yI₀ from hI₀).comp_inv rfl
  obtain ⟨_, _, _, _, yRd₀, yE₀, hRd₀, hE₀, e4₀⟩ := (show CodesA (Dt := Dt) (X := P.X)
    (ws := Cat.plusProgram ws) _ (fun _ => none) ([κ] ++ []) yD₀ from hD₀).tensor_inv rfl
  obtain ⟨κ1₀, hκ1₀, eRd₀⟩ := hRd₀.read_inv
  clear hκ1₀
  have eE₀ := hE₀.identity_inv.2
  have eP₀ := (codesA_idPorts_inv Cat ws hP₀).2
  have eD₀ := e4₀.trans (Alike.tensor eRd₀ eE₀)
  have hZ₀ : uO₀ ++ (Cat.pws ws [q]).map P.X.letterOf = [P.X.letterOf (A, true)] ++
      ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map P.X.letterOf ++
        (Cat.pws ws [q]).map P.X.letterOf) := by
    rw [eD₀.2.1]
    simp
  have hW₀ := (e2₀.trans (Alike.tensor e3₀ eP₀)).2.1
  have eY₀ : y₀.Alike (((rdC (P.X.letterOf (A, true)) ((fun _ => none) κ)).tensor
      (idW ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map P.X.letterOf ++
        (Cat.pws ws [q]).map P.X.letterOf))).comp
      (((yO₀.tensor (idW ((Cat.pws ws [q]).map P.X.letterOf))).comp (yR₀.cast hW₀ rfl)).cast hZ₀ rfl)) := by
    refine e1₀.trans ((Alike.comp (e2₀.trans (Alike.tensor e3₀ eP₀)) (alike_cast hW₀ rfl yR₀).symm).trans ?_)
    refine (Alike.comp (alike_tensor_comp_id _ _) (Alike.refl _)).trans ((alike_comp_assoc _ _ _).trans ?_)
    refine Alike.comp ?_ (alike_cast _ _ _).symm
    exact (Alike.tensor eD₀ (Alike.refl _)).trans ((alike_tensor_assoc _ _ _).trans
      (Alike.tensor (Alike.refl _) (alike_idW_tensor_idW _ _)))
  have eZ := (alike_cast hZ rfl ((yO.tensor (idW ((Cat.pws ws [q]).map P.X.letterOf))).comp (yR.cast hW rfl))).trans
    ((Alike.comp (Alike.tensor (codesA_congr _ _ hO hO₀ (by exact ⟨⟨ι, rfl, hoc⟩, codesAgree_of_varCount _ rfl⟩))
      (Alike.refl (idW ((Cat.pws ws [q]).map P.X.letterOf)))) ((alike_cast hW rfl yR).trans ((codesA_congr _ _ hR hR₀ (by exact
        ⟨codesAgree_of_varCount _ rfl, codesAgree_of_varCount _ rfl, codesAgree_of_varCount _ rfl,
          codesAgree_of_varCount _ rfl, ⟨ι', rfl, hoc'⟩,
          codesAgree_of_varCount _ (readsAt_varCount_id Cat ws leg hlegs hja _ _)⟩)).trans
        (alike_cast hW₀ rfl yR₀).symm))).trans
      (alike_cast hZ₀ rfl ((yO₀.tensor (idW ((Cat.pws ws [q]).map P.X.letterOf))).comp (yR₀.cast hW₀ rfl))).symm)
  refine ⟨_, _, _, eY, eZ.trans (Alike.trans ?_ eY₀.symm)⟩
  refine Alike.trans ?_ (Alike.comp ((Alike.tensor (rdC_none_alike _) (Alike.refl _)).trans
    (alike_idW_tensor_idW _ _)).symm (Alike.refl _))
  exact (alike_comp_idW_left _).symm

end SymPlGH.Paper.Section14Composite
