module

public import SymPlGH.Evaluation.Odd.Record.EntrySlotParts
public import SymPlGH.Evaluation.Odd.Record.ChartSlot

/-!
# The corner passing the readers moved by a slot move (Section 15, Theorem 15.20)

A slot move `g` of a group under which the whole lifts are slot covariant, lying in their slot group, keeping the
dimensions of the types, moving the passages of the types through the letters by the slot twist and reaching every
type, moves a corner `c` passing the readers of shared data to the corner `α_g c` passing the twisted readers:

* `WholeLifts.ReaderLaws.twist`: the projection rule for the twisted readers and their mates;
* `WholeLifts.reach_twist_ne_none`: a twisted reader cut by the moved corner and live at an atom reaches an atom;
* `WholeLifts.PassingCorner.twist`: the corner `α_g c`, the twisted cut readers, the twisted charts at the moved types
  `slot g ∘ ty` and their laws, a corner passing the readers of any shared data with the same pieces whose readers are
  the twisted readers (`PassingCorner.twist_c`, `PassingCorner.twist_ty`, `PassingCorner.twist_rd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}
variable {W : R.WholeLifts laws} {G : Subgroup R.Perms}

/-- The twist of the zero map is zero. -/
theorem otwist_zero' (g : R.Perms) {u v : List (Fin R.letters)} : otwist laws g (0 : R.OMap u v) = 0 :=
  (otwistL laws g u v).map_zero

/-- A left-linear map with zero twist is zero. -/
theorem eq_zero_of_otwist_eq_zero (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f)
    (h : otwist laws g f = 0) : f = 0 := by
  rw [← otwist_inv_otwist laws g hf, h, otwist_zero']

/-- **The slot twist of a mate is the mate of the twist**: the cup and the cap are fixed. -/
theorem otwist_mateLetter' (g : R.Perms) (b : Fin R.letters) (Θ : R.OMap [b] [b]) :
    otwist laws g (mateLetter laws b Θ) = mateLetter laws b (otwist laws g Θ) := by
  have hc : R.LeftLinear (ocast R (u' := [R.dual b] ++ ([b] ++ [R.dual b])) (by simp) rfl
      (otensor laws (ocap laws b) (oid laws [R.dual b]))) := leftLinear_ocast _ _ (leftLinear_otensor laws _ _)
  have hm : R.LeftLinear (otensor laws (oid laws [R.dual b]) (otensor laws Θ (oid laws [R.dual b]))) :=
    leftLinear_otensor laws _ _
  unfold mateLetter
  rw [otwist_ocast, otwist_ocomp laws g hc, otwist_ocomp laws g hm, otwist_ocast, otwist_ocast]
  simp only [otwist_otensor, otwist_oid, otwist_ocap, otwist_ocup]

/-- **The projection rule for the twisted readers** (the slot move carries the passages of the types with the
readers to those of the moved types with the twisted readers): readers obeying the projection rule give twisted readers
obeying it, when the slot move moves the passages through the letters by the slot twist and reaches
every type. -/
theorem ReaderLaws.twist (hW : W.Laws) (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
    {rd : R.PieceReaders base}
    (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c)))
    (hsurj : ∀ t, ∃ t₀, W.slot g t₀ = t) (hR : W.ReaderLaws rd) :
    W.ReaderLaws (twistReaders laws g rd) where
  pass_reader t a := by
    obtain ⟨t₀, rfl⟩ := hsurj t
    have hw := hS.word_slot g hg t₀
    apply eq_of_heq
    refine HEq.trans (b := otwist laws g (ocomp laws (W.pass t₀ (base a)) (otensor laws (W.proj t₀) (rd a)))) ?_
      (HEq.trans (b := otwist laws g (ocomp laws (otensor laws (rd a) (W.proj t₀)) (W.pass t₀ (base a))))
        (heq_of_eq (congrArg _ (hR.pass_reader t₀ a))) ?_)
    · rw [otwist_ocomp laws g (hW.obimod_pass t₀ _).1, otwist_otensor]
      exact heq_ocomp (by rw [hw]) (by rw [hw]) (by rw [hw]) (hP t₀ _)
        (heq_otensor hw hw rfl rfl (heq_proj_slot hS hg t₀) HEq.rfl)
    · rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor]
      exact heq_ocomp (by rw [hw]) (by rw [hw]) (by rw [hw])
        (heq_otensor rfl rfl hw.symm hw.symm HEq.rfl (heq_proj_slot hS hg t₀).symm) (hP t₀ _).symm
  pass_mateReader t a := by
    obtain ⟨t₀, rfl⟩ := hsurj t
    have hw := hS.word_slot g hg t₀
    apply eq_of_heq
    refine HEq.trans (b := otwist laws g (ocomp laws (W.pass t₀ (R.dual (base a)))
        (otensor laws (W.proj t₀) (mateLetter laws (base a) (rd a))))) ?_
      (HEq.trans (b := otwist laws g (ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (W.proj t₀))
          (W.pass t₀ (R.dual (base a)))))
        (heq_of_eq (congrArg _ (hR.pass_mateReader t₀ a))) ?_)
    · rw [otwist_ocomp laws g (hW.obimod_pass t₀ _).1, otwist_otensor, otwist_mateLetter']
      exact heq_ocomp (by rw [hw]) (by rw [hw]) (by rw [hw]) (hP t₀ _)
        (heq_otensor hw hw rfl rfl (heq_proj_slot hS hg t₀) HEq.rfl)
    · rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_mateLetter']
      exact heq_ocomp (by rw [hw]) (by rw [hw]) (by rw [hw])
        (heq_otensor rfl rfl hw.symm hw.symm HEq.rfl (heq_proj_slot hS hg t₀).symm) (hP t₀ _).symm

/-- **The twisted readers reach the moved atoms**: if every reader cut by `c` live at an atom reaches an atom, so does
every twisted reader, the atom `e` being the move of the atom `α_g⁻¹ e`. -/
theorem reach_twist_ne_none (hW : W.Laws) {g : R.Perms} (hgs : g ∈ W.slotGroup) {rd : R.PieceReaders base}
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (a : Fin p) (e : W.Atom) (he : ocut R e.1 (twistReaders laws g rd a) ≠ 0) :
    W.reach (twistReaders laws g rd) a e ≠ none := by
  classical
  set e₀ := slotAtom hW g⁻¹ (W.slotGroup.inv_mem hgs) e
  have hee : e.1 = R.slotAction g *ᵥ e₀.1 := (PhaseMember.slotAction_inv_cancel laws g e.1).symm
  have htw : ocut R e.1 (twistReaders laws g rd a) = otwist laws g (ocut R e₀.1 (rd a)) := by
    rw [otwist_ocut laws g e₀.2.1.1, ← hee]
    rfl
  have h₀ : ocut R e₀.1 (rd a) ≠ 0 := by
    intro h0
    exact he (by rw [htw, h0, otwist_zero'])
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hreach a e₀ h₀)
  have hk' := (W.reach_some hk).2
  set k' := slotAtom hW g hgs k
  have hrk : ocut R e.1 (twistReaders laws g rd a) = rcut laws k'.1 (twistReaders laws g rd a) := by
    rw [htw, hk', otwist_rcut laws g k.2.1.1]
    rfl
  unfold reach
  split_ifs with h
  · exact Option.some_ne_none _
  · exact absurd ⟨k', he, hrk⟩ h

namespace PassingCorner

variable {S : VerShared R laws} (K : W.PassingCorner S) (hW : W.Laws) (hS : W.SlotCovariant G) {g : R.Perms}
  (hg : g ∈ G) (hgs : g ∈ W.slotGroup) (hdim : ∀ t, W.dim (W.slot g t) = W.dim t)
  (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c))) (hsurj : ∀ t, ∃ t₀, W.slot g t₀ = t)

include K in
/-- The readers cut by the corner are bimodule maps. -/
theorem obimod_rd (a : Fin S.pieces) : R.OBimod laws (K.rd a) := by
  rw [K.hrd a]
  exact obimod_ocut K.hc (S.obimod_reader a)

/-- **The corner passing the readers moved by a slot move** (Theorem 15.20, the cuts moved by a slot move): the
corner `α_g c`, the readers cut by `c` twisted by `g`, the twisted charts at the moved types `slot g ∘ ty` with their
laws, and the projection rule; a corner passing the readers of every shared data with the pieces of `S` whose readers
are the readers of `S` twisted by `g` (moved slots, spins, parities and block spinors being free). -/
def twist (spin' : Fin S.pieces → ℕ) (spin_pos' : ∀ a, 0 < spin' a) (parity' : Fin S.pieces → ℕ → ZMod 2)
    (slotOf' : (a : Fin S.pieces) → Fin (max 1 (R.readerCount (S.base a))))
    (slot_injective' : ∀ a a', (⟨S.base a, slotOf' a⟩ : R.SlotPiece) = ⟨S.base a', slotOf' a'⟩ →
      0 < R.readerCount (S.base a) → a = a')
    (reader_slotOf' : ∀ a, twistReaders laws g S.reader a = R.readerOfSlot laws ⟨S.base a, slotOf' a⟩)
    (blockCount' : ℕ) (blockSites' : Fin blockCount' → List (Fin S.pieces))
    (blockCoeff' : Fin blockCount' → List ℕ → ℂ) :
    W.PassingCorner ⟨S.pieces, S.base, spin', spin_pos', parity', twistReaders laws g S.reader, slotOf',
      slot_injective', reader_slotOf', blockCount', blockSites', blockCoeff'⟩ where
  c := R.slotAction g *ᵥ K.c
  rd := twistReaders laws g K.rd
  Ch := K.Ch.twist hS hg
  hCh := LocalCharts.Laws.twist hS hg K.Ch hW K.hCh hdim K.obimod_rd hP hsurj
  hrd a := by
    show otwist laws g (K.rd a) = ocut R (R.slotAction g *ᵥ K.c) (otwist laws g (S.reader a))
    rw [K.hrd a, otwist_ocut laws g K.hc]
  hR := ReaderLaws.twist hW hS hg hP hsurj K.hR
  hc := PhaseMember.isCentral_slotAction laws g K.hc
  hci := by rw [← R.slotAction_prod laws, K.hci]
  hcs := by rw [← R.slotAction_star laws, K.hcs]
  hpass a := by
    show ocut R (R.slotAction g *ᵥ K.c) (otwist laws g (S.reader a)) =
      rcut laws (R.slotAction g *ᵥ K.c) (otwist laws g (S.reader a))
    rw [← otwist_ocut laws g K.hc, ← otwist_rcut laws g K.hc, K.hpass a]
  hreach := reach_twist_ne_none hW hgs K.hreach

section Fields

variable (spin' : Fin S.pieces → ℕ) (spin_pos' : ∀ a, 0 < spin' a) (parity' : Fin S.pieces → ℕ → ZMod 2)
    (slotOf' : (a : Fin S.pieces) → Fin (max 1 (R.readerCount (S.base a))))
    (slot_injective' : ∀ a a', (⟨S.base a, slotOf' a⟩ : R.SlotPiece) = ⟨S.base a', slotOf' a'⟩ →
      0 < R.readerCount (S.base a) → a = a')
    (reader_slotOf' : ∀ a, twistReaders laws g S.reader a = R.readerOfSlot laws ⟨S.base a, slotOf' a⟩)
    (blockCount' : ℕ) (blockSites' : Fin blockCount' → List (Fin S.pieces))
    (blockCoeff' : Fin blockCount' → List ℕ → ℂ)

/-- **The moved corner is the slot move of the corner.** -/
theorem twist_c : (K.twist hW hS hg hgs hdim hP hsurj spin' spin_pos' parity' slotOf' slot_injective'
    reader_slotOf' blockCount' blockSites' blockCoeff').c = R.slotAction g *ᵥ K.c :=
  rfl

/-- **The types of the moved charts are the moved types.** -/
theorem twist_ty : (K.twist hW hS hg hgs hdim hP hsurj spin' spin_pos' parity' slotOf' slot_injective'
    reader_slotOf' blockCount' blockSites' blockCoeff').Ch.ty = W.slot g ∘ K.Ch.ty :=
  rfl

/-- **The moved cut readers are the twisted cut readers.** -/
theorem twist_rd : (K.twist hW hS hg hgs hdim hP hsurj spin' spin_pos' parity' slotOf' slot_injective'
    reader_slotOf' blockCount' blockSites' blockCoeff').rd = twistReaders laws g K.rd :=
  rfl

/-- **An atom below the corner moves to an atom below the moved corner.** -/
theorem prod_twist_c {e : R.Reg → L.K} (he : R.prod e K.c = e) :
    R.prod (R.slotAction g *ᵥ e) (K.twist hW hS hg hgs hdim hP hsurj spin' spin_pos' parity' slotOf'
      slot_injective' reader_slotOf' blockCount' blockSites' blockCoeff').c = R.slotAction g *ᵥ e := by
  rw [twist_c, ← R.slotAction_prod laws, he]

end Fields

end PassingCorner

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
