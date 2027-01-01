module

public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedSlots
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The letters of the bent datum with the wire read on words of wire letters (Section 15)

See Section 15.

The bent datum with the wire (`bendWireDatum`) has the letters, the opened maps and the bimodule maps of the datum with
the wire, so the readings of its letters on words of wire letters are those of the datum with the wire
(`wireφ`): bimodule maps (`bendWire_obimod_wireφ`), unitary (`wireφ_adj_comp`, `wireφ_comp_adj`) and fixed by the slot
twists (`bendWire_otwist_fusedWireIso`, `bendWire_otwist_fusedSourceIso`). Given passages of a host word through the
two wire letters, its passage through every letter (`bendWirePass`) is the given one at the wire letters and the
transported cable of the passages through the wire word at each fused letter; every letter other than the wire
letters is so read on two wire letters (`bendWirePass_fused`). For realized vacua at the bent datum whose passages
through the fused letters are these transported cables, the letters are read on words of wire letters
(`bendWireFusedLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.Rn RNatCell.Notation.RLaws RNatCell.Notation.Rb_3 RNatCell.Notation.lawsb_3

/-- **A bimodule map of the datum with the wire is a bimodule map of the bent datum.** -/
theorem bendWire_obimod {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v} (hf : (Rn).OBimod (RLaws) f) :
    (Rb).OBimod (lawsb) f :=
  hf

/-- **The wire letters of the datum with the wire**: `wire` and `wireDual`. -/
def WireLetter (c : Fin (Rn).letters) : Prop := c = RecordDatum.wire ∨ c = RecordDatum.wireDual

/-- The words of wire letters of the letters consist of wire letters. -/
theorem wireFl_wire (c : Fin (Rn).letters) : ∀ d ∈ X.wireFl R E c, X.WireLetter R E d := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · intro d hd
    exact Or.inl (List.mem_singleton.mp hd)
  · intro d hd
    exact Or.inr (List.mem_singleton.mp hd)
  · intro d hd
    rcases List.mem_cons.mp hd with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.mp h)
  · intro d hd
    rcases List.mem_cons.mp hd with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.mp h)

variable (UL : Matrix (Fin qP) (Fin qP) X.L.K) (hper : 1 < period) {U : Matrix (Fin qP) (Fin qP) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (V 1) (W 1) U)
  (h₂ : FrobCodeFamily.Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star))
  (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)

include hper h₁ h₂ hUL in
/-- **The readings of the letters on their words of wire letters are bimodule maps of the bent datum.** -/
theorem bendWire_obimod_wireφ (c : Fin (Rn).letters) : (Rb).OBimod (lawsb) (X.wireφ R E (RLaws) UL c) := by
  refine X.bendWire_obimod R E ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact RecordDatum.obimod_oid (RLaws) _
  · exact RecordDatum.obimod_oid (RLaws) _
  · exact X.obimod_fusedWireIso E (RLaws)
  · exact X.obimod_fusedSourceIso R E (RLaws) hper h₁ h₂ hUL

include hU hUL in
/-- The readings of the letters on their words of wire letters are isometries. -/
theorem wireφ_adj_comp (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (X.wireφ R E (RLaws) UL c)) (X.wireφ R E (RLaws) UL c) =
      RecordDatum.oid (RLaws) [c] := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · show RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.oid (RLaws) _))
      (RecordDatum.oid (RLaws) _) = _
    rw [RecordDatum.oadj_oid, RecordDatum.ocomp_oid_right]
  · show RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (RecordDatum.oid (RLaws) _))
      (RecordDatum.oid (RLaws) _) = _
    rw [RecordDatum.oadj_oid, RecordDatum.ocomp_oid_right]
  · exact X.fusedWireIso_adj_comp E (RLaws)
  · exact X.fusedSourceIso_adj_comp R E (RLaws) hU hUL

include hU hUL in
/-- The readings of the letters on their words of wire letters are coisometries. -/
theorem wireφ_comp_adj (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (X.wireφ R E (RLaws) UL c) (RecordDatum.oadj (RLaws) (X.wireφ R E (RLaws) UL c)) =
      RecordDatum.oid (RLaws) (X.wireFl R E c) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · show RecordDatum.ocomp (RLaws) (RecordDatum.oid (RLaws) _)
      (RecordDatum.oadj (RLaws) (RecordDatum.oid (RLaws) _)) = _
    rw [RecordDatum.oadj_oid, RecordDatum.ocomp_oid_right]
  · show RecordDatum.ocomp (RLaws) (RecordDatum.oid (RLaws) _)
      (RecordDatum.oadj (RLaws) (RecordDatum.oid (RLaws) _)) = _
    rw [RecordDatum.oadj_oid, RecordDatum.ocomp_oid_right]
  · exact X.fusedWireIso_comp_adj E (RLaws)
  · exact X.fusedSourceIso_comp_adj R E (RLaws) hU hUL

/-- The matching of coordinates of the left shore is fixed by the slot twists of the bent datum. -/
theorem bendWire_otwist_fusedWireIso (g : (Rb).Perms) :
    RecordDatum.otwist (lawsb) g (X.fusedWireIso E (RLaws)) = X.fusedWireIso E (RLaws) :=
  X.otwist_wireφ R E (RLaws) 0 g (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2))

/-- The source identification of the right shore is fixed by the slot twists of the bent datum. -/
theorem bendWire_otwist_fusedSourceIso (g : (Rb).Perms) :
    RecordDatum.otwist (lawsb) g (X.fusedSourceIso R E (RLaws) UL) = X.fusedSourceIso R E (RLaws) UL :=
  X.otwist_wireφ R E (RLaws) UL g (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2))

variable {h : List (Fin (Rn).letters)}

/-- The type of a passage of a host word through a letter of the bent datum. -/
abbrev BendPassTy (h : List (Fin (Rn).letters)) (c : Fin (Rn).letters) : Type := (Rb).OMap (h ++ [c]) ([c] ++ h)

/-- **The passage of a host word through every letter of the bent datum** (Lemma 15.17): through
the wire letters the given passages; through the fused letter of the left shore the cable of the passages through
`[wireDual, wire]` transported along the matching of coordinates, through the fused letter of the right shore the
cable of the passages through `[wireDual, wire]` transported along the source. -/
def bendWirePass (pw : X.BendPassTy R E h RecordDatum.wire) (pwd : X.BendPassTy R E h RecordDatum.wireDual) :
    ∀ c : Fin (Rn).letters, X.BendPassTy R E h c := fun c =>
  Fin.cases (motive := fun c => X.BendPassTy R E h c) pw
    (fun i => Fin.cases (motive := fun i => X.BendPassTy R E h i.succ) pwd
      (fun b => Fin.cases (motive := fun b => X.BendPassTy R E h b.succ.succ)
        (RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
          (X.fusedWireIso E (RLaws)))
        (fun j => Fin.cases (motive := fun j => X.BendPassTy R E h j.succ.succ.succ)
          (RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
            (X.fusedSourceIso R E (RLaws) UL))
          (fun l => l.elim0) j) b) i) c

variable {pw : X.BendPassTy R E h RecordDatum.wire} {pwd : X.BendPassTy R E h RecordDatum.wireDual}

/-- The passage through the wire letter `wire` is the given one. -/
theorem bendWirePass_wire : X.bendWirePass R E UL pw pwd RecordDatum.wire = pw := rfl

/-- The passage through the wire letter `wireDual` is the given one. -/
theorem bendWirePass_wireDual : X.bendWirePass R E UL pw pwd RecordDatum.wireDual = pwd := rfl

/-- The passage through the fused letter of the left shore is the cable through `[wireDual, wire]` along the matching
of coordinates. -/
theorem bendWirePass_fused0 :
    X.bendWirePass R E UL pw pwd (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
        (X.fusedWireIso E (RLaws)) := rfl

/-- The passage through the fused letter of the right shore is the cable through `[wireDual, wire]` along the source. -/
theorem bendWirePass_fused1 :
    X.bendWirePass R E UL pw pwd (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
        (X.fusedSourceIso R E (RLaws) UL) := rfl

/-- **Every letter of the datum with the wire is a wire letter or a fused letter.** -/
theorem wireDatum_letters_cases (c : Fin (Rn).letters) :
    c = RecordDatum.wire ∨ c = RecordDatum.wireDual ∨
      c = RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2) ∨
        c = RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2) :=
  Fin.cases (Or.inl rfl) (fun i => Fin.cases (Or.inr (Or.inl rfl))
    (fun b => Fin.cases (Or.inr (Or.inr (Or.inl rfl))) (fun j => Fin.cases (Or.inr (Or.inr (Or.inr rfl)))
      (fun l => l.elim0) j) b) i) c

include hper h₁ h₂ hUL in
/-- **The passages through all letters are bimodule maps** when those through the wire letters are. -/
theorem obimod_bendWirePass (hpw : (Rb).OBimod (lawsb) pw) (hpwd : (Rb).OBimod (lawsb) pwd)
    (c : Fin (Rn).letters) : (Rb).OBimod (lawsb) (X.bendWirePass R E UL pw pwd c) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact hpw
  · exact hpwd
  · exact RecordDatum.obimod_fusedPassO (lawsb) hpwd hpw (X.bendWire_obimod R E (X.obimod_fusedWireIso E (RLaws)))
  · exact RecordDatum.obimod_fusedPassO (lawsb) hpwd hpw
      (X.bendWire_obimod R E (X.obimod_fusedSourceIso R E (RLaws) hper h₁ h₂ hUL))

include hper h₁ h₂ hU hUL in
/-- **Every letter other than the wire letters is read on two wire letters by a slot fixed unitary bimodule map**,
its passage being the transported cable of the passages through the two (Lemma 15.17). -/
theorem bendWirePass_fused (c : Fin (Rn).letters) (hc : ¬ X.WireLetter R E c) :
    ∃ (x y : Fin (Rn).letters) (φ : (Rb).OMap [c] [x, y]), X.WireLetter R E x ∧ X.WireLetter R E y ∧
      (Rb).OBimod (lawsb) φ ∧
      RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) φ) φ = RecordDatum.oid (lawsb) [c] ∧
      RecordDatum.ocomp (lawsb) φ (RecordDatum.oadj (lawsb) φ) = RecordDatum.oid (lawsb) [x, y] ∧
      (∀ g, RecordDatum.otwist (lawsb) g φ = φ) ∧
      X.bendWirePass R E UL pw pwd c = RecordDatum.fusedPassO (lawsb)
        (X.bendWirePass R E UL pw pwd x) (X.bendWirePass R E UL pw pwd y) φ := by
  revert hc
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact fun hc => (hc (Or.inl rfl)).elim
  · exact fun hc => (hc (Or.inr rfl)).elim
  · exact fun _ => ⟨RecordDatum.wireDual, RecordDatum.wire, X.fusedWireIso E (RLaws), Or.inr rfl, Or.inl rfl,
      X.bendWire_obimod R E (X.obimod_fusedWireIso E (RLaws)), X.fusedWireIso_adj_comp E (RLaws),
      X.fusedWireIso_comp_adj E (RLaws), X.bendWire_otwist_fusedWireIso R E, rfl⟩
  · exact fun _ => ⟨RecordDatum.wireDual, RecordDatum.wire, X.fusedSourceIso R E (RLaws) UL, Or.inr rfl, Or.inl rfl,
      X.bendWire_obimod R E (X.obimod_fusedSourceIso R E (RLaws) hper h₁ h₂ hUL),
      X.fusedSourceIso_adj_comp R E (RLaws) hU hUL, X.fusedSourceIso_comp_adj R E (RLaws) hU hUL,
      X.bendWire_otwist_fusedSourceIso R E UL, rfl⟩

include hper h₁ h₂ hU hUL in
/-- **The letters of the bent datum read on words of wire letters** (Lemma 15.17), for realized
vacua at the bent datum passing the fused letter of each shore by the cable of their passages through its wire word,
transported along its identification. -/
def bendWireFusedLetters (Xv : RecordDatum.RecordVacua (lawsb))
    (h2 : ∀ v, Xv.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Xv.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedSourceIso R E (RLaws) UL)) :
    Xv.FusedLetters where
  wire := X.WireLetter R E
  fl := X.wireFl R E
  fl_wire := X.wireFl_wire R E
  φ := X.wireφ R E (RLaws) UL
  obimod_φ := X.bendWire_obimod_wireφ R E UL hper h₁ h₂ hUL
  φ_iso := X.wireφ_adj_comp R E UL hU hUL
  φ_coiso := X.wireφ_comp_adj R E UL hU hUL
  pass_fl v c := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
      i) c
    · exact RecordDatum.RecordVacua.FusedLetters.pass_fl_self v _
    · exact RecordDatum.RecordVacua.FusedLetters.pass_fl_self v _
    · exact RecordDatum.RecordVacua.FusedLetters.pass_fl_fusedPassO v
        (X.bendWire_obimod R E (X.obimod_fusedWireIso E (RLaws))) (h2 v)
    · exact RecordDatum.RecordVacua.FusedLetters.pass_fl_fusedPassO v
        (X.bendWire_obimod R E (X.obimod_fusedSourceIso R E (RLaws) hper h₁ h₂ hUL)) (h3 v)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
