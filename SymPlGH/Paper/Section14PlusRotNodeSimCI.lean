module

public import SymPlGH.Paper.Section14PlusRotOuterSim
public import SymPlGH.Paper.Section14PlusNodeSimInv
public import SymPlGH.Paper.Section14PlusPartialSimBody

/-!
# The step of the simulation at the map of a rotated form, with the facts of the earlier discs (Lemma 14.36)

At the map of a rotated form `.rotMap tR tL j k` of the family with the seams, the parts of the node are those of its
disc `Δ'` (`discParts`). Where the expansion of the node is `x`, its disc and the body of its disc simulate `x`
(`rotMap_ptSim`, `ptSim_body_of_disc`): the map `j` and its disc simulate each other and count their variables (the
hypotheses of the step at the earlier nodes), the disc with the seams agrees with its regrouping (`hRG`), the sides
satisfy `RotSideOK` (`hsides`), and the valuations of `A` extend from the keys of the disc of the map to those of the
disc of the node (`hA`). So the step of the induction holds at the node (`nodeSimStepCI'_rotMap`, `NodeSimStepCI'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The step of the simulation at the map of a rotated form** (`NodeSimStepCI'`, the maps of rotated forms keyed by
`rotTextKeys` and `rotDiscKeysS`), from the agreement of the disc with the seams with its regrouping (`hRG`), the
conditions of the sides in the environments of the step (`hsides`), and the extension of the valuations of `A` to the
keys of the disc (`hne`, `hA`). -/
theorem nodeSimStepCI'_rotMap (Dt : PTData P.R.signature d) (A : Set (PlusVarKey → Option (Fin d))) {dimE : ℕ → ℕ}
    (F : KitAtTransFold Cat dimE) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (cands : Bool → List Letter) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (jA jI : Bool → ℕ → ℕ)
    (i tR tL j k : ℕ)
    (hRG : ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey) (c : CExpr P.R.signature),
      rotMapDisc' Cat ws legD cands K legs (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped Cat ws legD cands K legs (some dJ) i tR tL j k = some c → ∀ ρ α,
        Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
            (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) =
          Dt.denC P.X (Cat.plusProgram ws) ρ c α (rotRegroupedKeys Cat ws legD K legs jA jI i tR tL j k dk))
    (hsides : ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
      (envKP : ℕ → KeyParts),
      (∀ j' Δ, (penv j').disc = some Δ → DiscInv Cat ws P.X legs j' Δ) →
      (∀ j', PartsCount Cat ws P.X (env j') (envK j') (penv j') (envKP j')) →
      (∀ j', PartsSim Cat ws Dt P.X A (env j') (envK j') (penv j') (envKP j')) →
      ∀ lR lL lJ cJ cR cL cLt cRt oR oL ss xR xL, legs tR = some lR → legs tL = some lL →
        legs j = some lJ → splitItems ws k lJ.2 = some cJ →
        splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR →
        splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL → splitItems ws k lL.2 = some cLt →
        splitItems ws k lR.2 = some cRt → cJ.1.all (itemIsNode ws) = true →
        SideSpec Cat ws legD K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
          (itemsWord ws cRt.2) oR →
        SideSpec Cat ws legD K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
          (itemsWord ws cLt.2) oL →
        seamsOf Cat ws legD cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss →
        env tR = some xR → env tL = some xL →
        RotSideOK Cat ws Dt A legD jA jI i true cJ.1 cR.1 cRt.2 oR (ss.map Prod.fst) xR (envK tR) ∧
          RotSideOK Cat ws Dt A legD jA jI i false cJ.1 cL.1 cLt.2 oL (ss.map Prod.snd) xL (envK tL))
    (hne : A.Nonempty)
    (hA : ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey) (α : PlusVarKey → Option (Fin d)),
      rotMapDisc' Cat ws legD cands K legs (some dJ) i tR tL j k = some Δ' →
      dk.length = plusVarCount (flatten Cat ws (dJ.term (plusKinds Cat ws))) →
      (∃ (ρ : Dt.H) (m : DenMat Dt), Dt.denC P.X (Cat.plusProgram ws) ρ (flatten Cat ws (Δ'.term (plusKinds Cat ws))) α
        (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk) = some m ∧ m.2.2 ≠ 0) →
      (∃ α'' ∈ A, ∀ key ∈ dk, α'' key = α key) →
      ∃ α' ∈ A, ∀ key ∈ rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k dk, α' key = α key) :
    NodeSimStepCI' Cat K ws Dt P.X A legT legD legs G cands (rotTextKeys Cat ws legs)
      (rotDiscKeysS Cat ws legD K legs jA jI) i (.rotMap tR tL j k) := by
  intro _ env penv envK envKP hDI _ hC hS
  simp only [nodeDiscKeys]
  rw [nodePartsWith_rotMap]
  split
  · rename_i Δ' hΔ
    cases hdj : (penv j).disc with
    | none =>
        rw [hdj] at hΔ
        simp [rotMapDisc'] at hΔ
    | some dJ =>
        rw [hdj] at hΔ
        have hsim : ∀ x, Cat.nodePlus ws legT K legs env i (.rotMap tR tL j k) = some x →
            PTSim Dt P.X (Cat.plusProgram ws) A x (nodeTextKeys Cat ws legT K (rotTextKeys Cat ws legs) envK i
              (.rotMap tR tL j k)) (flatten Cat ws (Δ'.term (plusKinds Cat ws)))
              (KeyParts.ofDisc (rotDiscKeysS Cat ws legD K legs jA jI i tR tL j k (envKP j).disc)).disc := fun x hx =>
          rotMap_ptSim Cat ws Dt A F K legs cands legT legD jA jI hx hΔ
            (fun xJ h => (hS j).1 xJ dJ h hdj) (fun xJ h => ((hC j).1 xJ h).symm) ((hC j).2.1 dJ hdj).symm
            (fun c hc => hRG dJ Δ' _ c hΔ hc) (hsides env penv envK envKP hDI hC hS) hne (fun α => hA dJ Δ' _ α hΔ ((hC j).2.1 dJ hdj).symm)
        refine ⟨fun x Δ hx hd => ?_, fun x b hx hb => ?_, fun x t _ ht => by cases ht⟩
        · cases hd
          exact hsim x hx
        · cases hb
          exact ptSim_body_of_disc Cat ws Dt P.X A x _ _ Δ' (hsim x hx)
  · refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> simp at h

end SymPlGH.Paper.Section14Record
