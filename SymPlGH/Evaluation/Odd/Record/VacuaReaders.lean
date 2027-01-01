module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates

/-!
# The readers pass the vacua by the projection rule (Lemma 15.16)

Lemma 15.16 (for every lift X and every actual R-bimodule projection J on F_R(T),
T a physical word or a realised neutral object, the passage of X satisfies r_T(1_X (x) J) = (J (x) 1_X) r_T; for
central cuts, eY = Yk gives Y^v e = k Y^v by taking mates),
Lemma 15.17 (the readers of the pieces and their mates on the dual pairs; the doubled wire).

For realized vacua whose letters are read on words of wire letters (`RecordVacua.FusedLetters`):

* `RecordVacua.pass_natural_of_projRule`: **the passage of a vacuum through a letter is natural for every idempotent
  bimodule map of the letter whose carried map is of a class**, when the projection rule holds on the words of wire
  letters for that class and the passage is supported on the projection of the vacuum on its exit: the cable through
  the one-letter word is the passage followed by the projection.
* `RecordVacua.readers_of_projRule`: **the readers pass the vacua** (`RecordVacua.Readers`): idempotent bimodule readers
  with idempotent mates whose carried maps, and the carried maps of their mates, are of the class.
* `WireCell.pass_comp_e`, `WireCell.readers_of_projRule`: at the host of a lawful cell the passages are supported on
  the projection, so the readers pass its vacua.
* `wireSmReader_mate_idem`, `RecordVacua.readers_wireSmReader_of_projRule`: at the datum with the wire the readers of
  the slot pieces and the genuine dual pieces and their mates are idempotent, by the snake identities of the datum
  (`mateLetter_idem` carried by `adjoinWireMap`), so they pass the vacua when their carried maps and those of their
  mates are of the class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure (cab cab_unit_right)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (F : X.FusedLetters) {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}

/-- **The cable of a vacuum through a one-letter word is its passage** when the passage is supported on the
projection of the vacuum on its exit. -/
theorem vcable_single {v : X.V} {c : Fin R.letters}
    (hs : X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c) : X.vcable v [c] = X.pass v c := by
  refine wordRd_injective laws (X.obimod_vcable v [c]) (X.obimod_pass v c) ?_
  rw [wordRd_vcable]
  change cab (X.rP v c) ((ρ_ (X.rH v)).hom ≫ X.rE v ≫ (λ_ (X.rH v)).inv) = X.rP v c
  have e1 : (ρ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  have e2 : (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [cab_unit_right, e1, e2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id]
  exact hs

/-- **The passage of a vacuum through a letter is natural for an idempotent bimodule map of the letter whose carried
map is of the class** (Section 15), when the projection rule holds on the words of wire letters for the class and the
passage is supported on the projection of the vacuum on its exit. -/
theorem pass_natural_of_projRule (hw : X.ProjRuleOn F.wire Act) {v : X.V} {c : Fin R.letters}
    (hs : X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c) {J : R.OMap [c] [c]} (hb : R.OBimod laws J)
    (hi : ocomp laws J J = J) (hA : Act (F.flatConj J)) :
    ocomp laws (X.pass v c) (otensor laws (oid laws (X.host v)) J) =
      ocomp laws (otensor laws J (oid laws (X.host v))) (X.pass v c) := by
  have h := projRule_of_fused F hw v J hA hb 1 one_ne_zero (by rw [inv_one, one_smul]; exact hi)
  rwa [vcable_single hs] at h

/-- **The readers pass the vacua** (Lemmas 15.16 and 15.17): when the projection rule holds on the words
of wire letters for a class, the passages are supported on the projections of the vacua on their exits, and the
readers and their mates are idempotent bimodule maps whose carried maps are of the class. -/
theorem readers_of_projRule (hw : X.ProjRuleOn F.wire Act)
    (hs : ∀ v c, X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c) {p : ℕ}
    {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hmi : ∀ a, ocomp laws (mateLetter laws (base a) (rd a)) (mateLetter laws (base a) (rd a)) =
      mateLetter laws (base a) (rd a))
    (hA : ∀ a, Act (F.flatConj (rd a))) (hAm : ∀ a, Act (F.flatConj (mateLetter laws (base a) (rd a)))) :
    X.Readers rd where
  reader v a := pass_natural_of_projRule F hw (hs v _) (hrb a) (hri a) (hA a)
  mate v a := pass_natural_of_projRule F hw (hs v _) (obimod_mateLetter (hrb a)) (hmi a) (hAm a)

end RecordVacua

namespace WireCell

variable {C : WireCell laws}

/-- **The passages of the host of a lawful cell are supported on its projection on their exits.** -/
theorem pass_comp_e (hC : C.Laws) (v : C.V) (c : Fin R.letters) :
    C.vacua.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ C.vacua.rE v) = C.vacua.rP v c := by
  conv_lhs => rw [← hC.letter.pass_supp c v]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, (hC.vac v).e_idem,
    hC.letter.pass_supp c v]

/-- **The readers pass the vacua of the host of a lawful cell** (Lemma 15.16), when the projection rule
holds on the words of wire letters for a class containing the carried readers and the carried mates of the readers,
the readers and their mates being idempotent bimodule maps. -/
theorem readers_of_projRule (hC : C.Laws) (F : C.vacua.FusedLetters)
    {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hw : C.vacua.ProjRuleOn F.wire Act)
    {p : ℕ} {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hmi : ∀ a, ocomp laws (mateLetter laws (base a) (rd a)) (mateLetter laws (base a) (rd a)) =
      mateLetter laws (base a) (rd a))
    (hA : ∀ a, Act (F.flatConj (rd a))) (hAm : ∀ a, Act (F.flatConj (mateLetter laws (base a) (rd a)))) :
    C.vacua.Readers rd :=
  RecordVacua.readers_of_projRule F hw (pass_comp_e hC) rd hrb hri hmi hA hAm

end WireCell

/-! ### The readers of the slot pieces and the genuine dual pieces at the datum with the wire -/

section Wire

variable {W : R.WireLetters}

/-- **The mates of the readers of the slot pieces and the genuine dual pieces are idempotent** at the datum with the
wire, by the snake identities of the datum: the mate is carried to the embedded letter. -/
theorem wireSmReader_mate_idem (laws : R.Laws) (hW : W.Laws) (snake : R.Snake) (p : Fin R.slotMatePieces) :
    ocomp (adjoinWire_laws laws hW)
        (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) p) (wireSmReader W laws p))
        (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) p) (wireSmReader W laws p)) =
      mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) p) (wireSmReader W laws p) := by
  have h := congrArg (adjoinWireMap W [R.dual (R.smBase p)] [R.dual (R.smBase p)])
    (mateLetter_idem laws snake (R.obimod_smReader laws p) (R.smReader_idem laws snake p))
  rw [adjoinWire_map_ocomp laws hW, adjoinWire_map_mateLetter laws hW] at h
  exact h

/-- **The readers of the slot pieces and the genuine dual pieces pass the vacua at the datum with the wire**
(Lemmas 15.16, 15.17 and 15.18): when the projection rule holds on the words of wire letters for a
class containing their carried maps and those of their mates, the passages being supported on the projections of the
vacua on their exits and the snake identities of the datum holding. -/
theorem RecordVacua.readers_wireSmReader_of_projRule (laws : R.Laws) (hW : W.Laws) (snake : R.Snake)
    {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
    {Act : ∀ {u : List (Fin (R.adjoinWire W).letters)}, (R.adjoinWire W).OMap u u → Prop}
    (hw : X.ProjRuleOn F.wire Act)
    (hs : ∀ v c, X.rP v c ≫ ((⟨[c]⟩ : WordCat (adjoinWire_laws laws hW)) ◁ X.rE v) = X.rP v c)
    (hA : ∀ p, Act (F.flatConj (wireSmReader W laws p)))
    (hAm : ∀ p, Act (F.flatConj (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) p)
      (wireSmReader W laws p)))) :
    X.Readers (wireSmReader W laws) :=
  RecordVacua.readers_of_projRule F hw hs (wireSmReader W laws) (obimod_wireSmReader laws hW)
    (fun p => by
      have h := congrArg (adjoinWireMap W [R.smBase p] [R.smBase p]) (R.smReader_idem laws snake p)
      rw [adjoinWire_map_ocomp laws hW] at h
      exact h)
    (wireSmReader_mate_idem laws hW snake) hA hAm

end Wire

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
