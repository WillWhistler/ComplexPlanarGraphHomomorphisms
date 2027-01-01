module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRoot

/-!
# The island sites with the bank start at a detached tree (Section 14.10; Lemma 14.37)

At a detached tree whose inclusion has one bank leg (a reader or an identity) and identity colour legs, against its
evaluation (the island core after the same bank leg, beside the identity of the empty word), the island sites with the
bank start are the sites of the bank leg kept as it is, the forced label of the inclusion, and the island sites of the
rest of the tree against the rest of the island core (`islandSitesB_detached`), the sites of `matchAt_islandRoot`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr WordProgram Word Letter CompressedExpansion)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (X : CompressedExpansion P.R.signature)
  (wsP : WordProgram)

/-- A bank leg: a reader of a letter, or an identity. -/
def IsBankLeg (l : CExpr P.R.signature) : Prop := (∃ a, l = .read a) ∨ ∃ p, l = .identity p

theorem reflSites_bankLeg {l : CExpr P.R.signature} (hl : IsBankLeg l) {d : ℕ} (e : ℕ × Bool) :
    ((reflSrc X wsP (.tensor l (.identity e)), reflForced X wsP (.tensor l (.identity e))) :
        List (Option ℕ) × List (Option (Fin d))) =
      if isReadLeg l then ([some 0], [none]) else ([], []) := by
  rcases hl with ⟨a, rfl⟩ | ⟨p, rfl⟩
  · simp [reflSrc, reflForced, CExpr.vars, CExpr.expandVars, isReadLeg]
  · simp [reflSrc, reflForced, CExpr.vars, CExpr.expandVars, isReadLeg]

/-- **The island sites with the bank start at a detached tree.** -/
theorem islandSitesB_detached (fc : Fin P.R.signature.coupons → Bool) {d : ℕ} (c₁ : Fin d)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (hx : IsBankLeg (lg 0 x))
    (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p) (a b g : CExpr P.R.signature)
    (e : ℕ × Bool) (l : ℕ) (pN root : ℕ × Bool) (core : CExpr P.R.signature) :
    islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF]) (.comp (.tensor a b) g))
        (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x]) (.comp (.table l pN root) core))) =
      (reflSrc X wsP (Cat.readsAt ws lg 0 [x]) ++ shiftSrc (reflForced (d := d) X wsP (Cat.readsAt ws lg 0 [x])).length
          ([] ++ shiftSrc 1 (islandSites fc c₁ (.comp (.tensor a b) g) core).1),
        reflForced X wsP (Cat.readsAt ws lg 0 [x]) ++ ([some c₁] ++ (islandSites fc c₁ (.comp (.tensor a b) g) core).2)) := by
  have hw := wrapUnits_wrapOcc_comp Cat ws lg hlg k [x] [cT, cF] a b g
  have hd : decoderUnits (CExpr.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x]) (.comp (.table l pN root) core))) =
      decoderUnits core := by
    obtain ⟨p, hp⟩ | ⟨p, hp⟩ := hx <;>
      simp [decoderUnits, PlusCatalogue.readsAt, hp]
  have hs := islandSites_cons_forced fc c₁ hw hk hd
  obtain ⟨pT, hpT⟩ := hT
  obtain ⟨pF, hpF⟩ := hF
  have hsites := reflSites_bankLeg (d := d) X wsP hx (Cat.emptyAddr ws, false)
  have hr : Cat.readsAt ws lg 0 [x] = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [← hr] at hsites
  have hflags1 : chainFlags (Cat.readsAt ws lg 0 [x]) = [isReadLeg (lg 0 x)] := rfl
  have hflags2 : chainFlags (Cat.readsAt ws lg 1 [cT, cF]) = [false, false] := by
    simp [PlusCatalogue.readsAt, chainFlags, hpT, hpF, isReadLeg]
  have h1 := congrArg Prod.fst hsites
  have h2 := congrArg Prod.snd hsites
  simp only at h1 h2
  unfold islandSitesB
  rw [hs]
  simp only [catSites, List.nil_append, length_unitsForced_single, h1, h2]
  rcases hx with ⟨y, hy⟩ | ⟨p, hy⟩
  · have hread : isReadLeg (lg 0 x) = true := by rw [hy]; rfl
    simp [hw, WrapUnit.nVars, bankSrc, unitsForced, hflags1, hflags2, hread, hk, shiftSrc_shiftSrc]
  · have hread : isReadLeg (lg 0 x) = false := by rw [hy]; rfl
    simp [hw, WrapUnit.nVars, bankSrc, unitsForced, hflags1, hflags2, hread, hk]

end SymPlGH.Paper.Section14Record
