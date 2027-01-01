module

public import SymPlGH.Paper.Section15CutsTestStrandNat
public import SymPlGH.Paper.Section15CutsTestStrandCable
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitRule

/-!
# Section 15.12, clause (T0) on the fused letters: the projection rule of a test from the words of wire letters

Lemma 15.16 (an `A`-bimodule projection on `F_A(T)` is carried to the words of the realisation and back through the
two free presentations) and Lemma 15.17 (the coordinates of a fused letter and of its wire word are one type, and its
passage is that of the wire word letter by letter), for any cable of passages through the letters whose passages
through the fused letters are the transports of the passages through their words of wire letters:

* `letterCable_flat`: **the cable through a word is the transport of the cable through its word of wire letters**;
* `cableNat_of_flat`: **a bimodule map of a word is natural for the cable when its carried map is natural for the
  cable through the word of wire letters**;
* `TestLetters.FusedPasses`, `TestLetters.projRule_of_wire`: **a test whose passages through the fused letters are
  the transports of those through the wire letters has the projection rule at every word for the maps whose carried
  maps are of a class, from the projection rule on the words of wire letters**;
* `TestLetters.cableNat_otwist`: the rule carried to the slot twists of the tests.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (F : X.FusedLetters)

variable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The cable of passages through a word is the transport of its cable through the word of wire letters**, when the
passage through each letter is the transport of the cable through its word of wire letters. -/
theorem letterCable_flat (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))
    (hpf : ∀ c, wordRd laws (pass c) = passAlong (wordDagger laws)
      (wcable laws (𝟙 (⟨h⟩ : WordCat laws)) (fun d => wordRd laws (pass d)) (F.fl c)) (wordRd laws (F.φ c)))
    (u : List (Fin R.letters)) :
    letterCable laws e pass u = ocomp laws (otensor laws (oadj laws (F.flatMap u)) (oid laws h))
      (ocomp laws (letterCable laws e pass (F.flat u)) (otensor laws (oid laws h) (F.flatMap u))) := by
  have hΦ := F.obimod_flatMap u
  have hc := obimod_letterCable laws he hp
  refine wordRd_injective laws (hc u) (obimod_ocomp (obimod_otensor (obimod_oadj laws hΦ)
    (obimod_oid laws _)) (obimod_ocomp (hc _) (obimod_otensor (obimod_oid laws _) hΦ))) ?_
  rw [wordRd_ocomp laws (obimod_ocomp (hc _) (obimod_otensor (obimod_oid laws _) hΦ))
      (obimod_otensor (obimod_oadj laws hΦ) (obimod_oid laws _)),
    wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hΦ) (hc _),
    wordRd_otensor laws (obimod_oid laws _) hΦ, wordRd_otensor laws (obimod_oadj laws hΦ) (obimod_oid laws _),
    wordRd_oid, wordRd_oadj laws hΦ, wordRd_letterCable laws he hp, wordRd_letterCable laws he hp,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, F.wordRd_flatMap u, Category.assoc]
  exact wcable_flat laws (fun d => wordRd laws (pass d)) (fun c => wordRd laws (F.φ c)) hpf (wordRd laws e) u

/-- **A bimodule map of a word is natural for a cable of passages when its carried map is natural for the cable
through the word of wire letters** (Lemma 15.16, the transport back through the presentations; Lemma 15.17). -/
theorem cableNat_of_flat (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))
    (hpf : ∀ c, wordRd laws (pass c) = passAlong (wordDagger laws)
      (wcable laws (𝟙 (⟨h⟩ : WordCat laws)) (fun d => wordRd laws (pass d)) (F.fl c)) (wordRd laws (F.φ c)))
    {u : List (Fin R.letters)} {J : R.OMap u u} (hb : R.OBimod laws J)
    (hJ : CableNat laws (letterCable laws e pass (F.flat u)) (F.flatConj J)) :
    CableNat laws (letterCable laws e pass u) J := by
  unfold CableNat at hJ ⊢
  have hc := obimod_letterCable laws he hp
  have hΦ := F.obimod_flatMap u
  have hb' := F.obimod_flatConj hb
  have hnW := congrArg (wordRd laws) hJ
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hb') (hc _),
    wordRd_ocomp laws (hc _) (obimod_otensor hb' (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) hb', wordRd_otensor laws hb' (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, FusedLetters.flatConj_def, F.wordRd_conj hb] at hnW
  have hiso := F.wordRd_flatMap_iso u
  refine wordRd_injective laws (obimod_ocomp (hc u) (obimod_otensor (obimod_oid laws _) hb))
    (obimod_ocomp (obimod_otensor hb (obimod_oid laws _)) (hc u)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hb) (hc u),
    wordRd_ocomp laws (hc u) (obimod_otensor hb (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) hb, wordRd_otensor laws hb (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, letterCable_flat F he hp hpf u]
  rw [wordRd_ocomp laws (obimod_ocomp (hc _) (obimod_otensor (obimod_oid laws _) hΦ))
      (obimod_otensor (obimod_oadj laws hΦ) (obimod_oid laws _)),
    wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hΦ) (hc _),
    wordRd_otensor laws (obimod_oid laws _) hΦ, wordRd_otensor laws (obimod_oadj laws hΦ) (obimod_oid laws _),
    wordRd_oid, wordRd_oadj laws hΦ, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]
  set Φ := wordRd laws (F.flatMap u)
  set Jw := wordRd laws J
  set V := wordRd laws (letterCable laws e pass (F.flat u))
  set J' := (wordDagger laws).adjoint Φ ≫ Jw ≫ Φ with hJ'e
  have e1 : ((⟨h⟩ : WordCat laws) ◁ Jw) ≫ ((⟨h⟩ : WordCat laws) ◁ Φ) =
      ((⟨h⟩ : WordCat laws) ◁ Φ) ≫ ((⟨h⟩ : WordCat laws) ◁ J') := by
    rw [hJ'e, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc Φ,
      hiso, Category.id_comp]
  have e2 : J' ≫ (wordDagger laws).adjoint Φ = (wordDagger laws).adjoint Φ ≫ Jw := by
    rw [hJ'e, Category.assoc, Category.assoc, hiso, Category.comp_id]
  calc ((⟨h⟩ : WordCat laws) ◁ Jw) ≫ ((⟨h⟩ : WordCat laws) ◁ Φ) ≫ V ≫
        ((wordDagger laws).adjoint Φ ▷ (⟨h⟩ : WordCat laws))
      = ((⟨h⟩ : WordCat laws) ◁ Φ) ≫ ((⟨h⟩ : WordCat laws) ◁ J') ≫ V ≫
          ((wordDagger laws).adjoint Φ ▷ (⟨h⟩ : WordCat laws)) := by
        rw [← Category.assoc ((⟨h⟩ : WordCat laws) ◁ Jw), e1, Category.assoc]
    _ = ((⟨h⟩ : WordCat laws) ◁ Φ) ≫ V ≫ (J' ▷ (⟨h⟩ : WordCat laws)) ≫
          ((wordDagger laws).adjoint Φ ▷ (⟨h⟩ : WordCat laws)) := by
        rw [← Category.assoc ((⟨h⟩ : WordCat laws) ◁ J') V, hnW, Category.assoc]
    _ = ((⟨h⟩ : WordCat laws) ◁ Φ) ≫ V ≫ ((wordDagger laws).adjoint Φ ▷ (⟨h⟩ : WordCat laws)) ≫
          (Jw ▷ (⟨h⟩ : WordCat laws)) := by
        rw [← MonoidalCategory.comp_whiskerRight J', e2, MonoidalCategory.comp_whiskerRight]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace TestLetters

variable {T : LiftTests R laws} (P : TestLetters T) {X : RecordVacua laws} (F : X.FusedLetters)

/-- **The passages of the tests through the fused letters are the transports of those through their words of wire
letters** (Lemma 15.17). -/
def FusedPasses : Prop :=
  ∀ i c, wordRd laws (P.pass i c) = passAlong (wordDagger laws)
    (wcable laws (𝟙 (⟨T.word i⟩ : WordCat laws)) (fun d => wordRd laws (P.pass i d)) (F.fl c)) (wordRd laws (F.φ c))

/-- **The projection rule of the tests on the words of wire letters for a class of maps**: the strand of every test
through every word of wire letters is natural for every bimodule map of the class with an idempotent nonzero
multiple. -/
def ProjRuleOnWire (Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop) : Prop :=
  ∀ (i : T.ι) (u : List (Fin R.letters)), (∀ c ∈ u, F.wire c) → ∀ J : R.OMap u u, Act J → R.OBimod laws J →
    ∀ c : L.K, c ≠ 0 → ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
      CableNat laws (P.strand.pass i u) J

/-- **The projection rule of the tests at every word** (Lemmas 15.16 and 15.17): from the projection rule on the words
of wire letters, the tests pass every bimodule map with an idempotent nonzero multiple whose carried map is of the
class. -/
theorem projRule_of_wire (hF : P.FusedPasses F) {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (hw : P.ProjRuleOnWire F Act) :
    P.strand.ProjRule (fun {u} (J : R.OMap u u) => Act (F.flatConj J)) := by
  refine TestStrand.projRule_of_cableNat fun i u J hA hb c hc idem => ?_
  exact RecordVacua.cableNat_of_flat F (T.obimod i) (P.obimod i) (hF i) hb
    (hw i (F.flat u) (F.flat_wire u) (F.flatConj J) hA (F.obimod_flatConj hb) c hc (F.flatConj_idem hb idem))

/-- **The projection rule of a test carried to a slot twist** (Section 15): when the test and its passages through the
letters are the slot twists by `g` of a projection and passages at the base, whose cable is natural for the idempotent
multiples of the untwisted maps, the strand of the test is natural for the map. -/
theorem cableNat_otwist (i : T.ι) {e₀ : R.OMap (T.word i) (T.word i)} (he₀ : R.LeftLinear e₀)
    (pass₀ : ∀ c : Fin R.letters, R.OMap (T.word i ++ [c]) ([c] ++ T.word i)) (g : R.Perms)
    (hT : T.proj i = otwist laws g e₀) (hp : ∀ c, P.pass i c = otwist laws g (pass₀ c))
    {u : List (Fin R.letters)} (J : R.OMap u u) (hb : R.OBimod laws J) (c : L.K) (hc : c ≠ 0)
    (idem : ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J)
    (hbase : ∀ J' : R.OMap u u, R.OBimod laws J' → ocomp laws (c⁻¹ • J') (c⁻¹ • J') = c⁻¹ • J' →
      J = otwist laws g J' → CableNat laws (letterCable laws e₀ pass₀ u) J') :
    CableNat laws (P.strand.pass i u) J := by
  have hpf : P.pass i = fun d => otwist laws g (pass₀ d) := funext hp
  rw [P.strand_pass, hT, hpf]
  exact letterCable_natural_otwist he₀ pass₀ g J hb c hc idem hbase

end TestLetters

end SymPlGH.Paper.Section15Steps
