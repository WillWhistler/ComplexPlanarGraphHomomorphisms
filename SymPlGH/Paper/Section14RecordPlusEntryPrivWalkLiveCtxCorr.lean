module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValue
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsFit

/-!
# The value and the start variable of a public coordinate of the second filling (Section 14.10, Lemma 14.47;
Lemma 14.37)

Two data of turn slots are **related at their values** (`ValRel`) when both are reference data whose members are read
at equal leaves, whose decorations are the same addresses read at equal leaves of the two programs, and whose labels
are related by the private variable of a public one; or both are the same explicit datum. When the common subterms of a
context have data related at their values word node by word node (`SiteCtx.NodesRel`), a reference datum of the first
filling at a turn coordinate carried by a letter of a common subterm has at the mapped coordinate of the second filling
the same value, and its start variable is the private variable of the public one (`corr_of_nodesRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Corr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

variable (H) in
/-- **Two data of turn slots related at their values**: reference data with members read at equal leaves, the same
decoration addresses read at equal leaves of the two programs, and labels related by the private variable of the
public one; or the same explicit datum. -/
def ValRel (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (Pq Pp : DecoProgram) (varOf : ℕ → ℕ) :
    SlotDatum RT → SlotDatum RT → Prop
  | .inl (aP, tP), .inl (aQ, tQ) => leafQ aQ = leafP aP ∧ aQ ≤ Nq ∧ aP ≤ Np ∧ tQ.2.2 = tP.2.2 ∧
      tQ.2.1.1 = varOf tP.2.1.1 ∧ ∀ h ∈ tP.2.2, decoOfAddr H Pq h = decoOfAddr H Pp h ∧ decoOfAddr H Pq h ≤ Nq ∧
        decoOfAddr H Pp h ≤ Np ∧ leafQ (decoOfAddr H Pq h) = leafP (decoOfAddr H Pp h)
  | .inr x, .inr x' => x' = x
  | _, _ => False

variable {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (T : LiftedLetters RT R₀.letters H) (lo lo' : Letter → Fin R₀.letters) (tl tl' : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (turns turns' : List (ℕ × DecoSel R₀ ℕ)) (lifts lifts' : List (List H))
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
include hact hmul

/-- **A public reference coordinate of the second filling has the public value and the private start variable**
(Lemma 14.47): when the common subterms have data related at their values word node by word node, every word
node of the two fillings has one datum per turn slot and the turn coordinates of the first filling are numbered leaf by
leaf, a reference datum of the first filling at a turn coordinate `m₀` carried by a letter of a common subterm has at
the mapped coordinate `m` of the second filling a reference datum with the same value, whose start variable is the
private variable of the public one. -/
theorem corr_of_nodesRel (Nq Np : ℕ) (leafQ leafP : ℕ → RT.Perms × H) (hq0 : leafQ 0 = (1, 1))
    (hp0 : leafP 0 = (1, 1)) (Pq Pp : DecoProgram) (varOf : ℕ → ℕ) (K : SiteCtx R₀.signature)
    (hN : K.NodesRel T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' Pp Pq
      (ValRel H Nq Np leafQ leafP Pq Pp varOf) 0 0 0 0)
    (hfL : ∀ e ∈ wordNodesFrom K.fillL 0 0, (nodeData T lo tl hreaders₀ turns lifts Pp e).length =
      nTurns X ws letterCup e.2.2)
    (hfR : ∀ e ∈ wordNodesFrom K.fillR 0 0, (nodeData T lo' tl' hreaders₀ turns' lifts' Pq e).length =
      nTurns X' ws' letterCup' e.2.2)
    (hT : TurnsIn X ws letterCup tabTurns (fun _ => True) K.fillL 0 0)
    {x : ℕ × ℕ} {m₀ : ℕ} (hx : K.OffAt 0 x.1) (hm : (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0)
    {dl : ℕ × DecoLetter} (hd : (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0)[m₀]? = some (.inl dl)) :
    turnValue H τ (leafBase Nq) Pq (turnDataL T lo' tl' hreaders₀ turns' lifts' Pq K.fillR 0) leafQ
        (K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀) =
      turnValue H τ (leafBase Np) Pp (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) leafP m₀ ∧
    svOf (turnDataL T lo' tl' hreaders₀ turns' lifts' Pq K.fillR 0)
        (K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀) =
      varOf (svOf (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0) m₀) := by
  have hd' : (turnDataL T lo tl hreaders₀ turns lifts Pp K.fillL 0)[m₀ - 0]? = some (.inl dl) := by
    simpa using hd
  obtain ⟨b, hb, hab⟩ := turnDataL_ctx T lo lo' tl tl' hreaders₀ turns turns' lifts lifts' Pp Pq
    (ValRel H Nq Np leafQ leafP Pq Pp varOf) X X' ws ws' letterCup letterCup' tabTurns K 0 0 0 0 0 0 hN hfL hfR hT
    x m₀ _ hx hm hd'
  rw [Nat.sub_zero] at hb
  obtain ⟨aP, tP⟩ := dl
  rcases b with ⟨aQ, tQ⟩ | b
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hab
    refine ⟨turnValue_eq_of_leaves hact hmul Nq Np leafQ leafP hq0 hp0 Pq Pp _ _ hb hd h4 h2 h3 h1 h6, ?_⟩
    simp only [svOf, hb, hd]
    exact h5
  · exact hab.elim

end Corr

end SymPlGH.Paper.Section14Record
