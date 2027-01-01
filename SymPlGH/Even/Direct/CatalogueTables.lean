module

public import SymPlGH.Even.Direct.DatumCatalogue
public import SymPlGH.Even.Direct.Compile.CompileProgramFresh
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The node tables of the compilation from a catalogue, and their programs

Lemma 14.34 (the nodes of the hierarchy; an occurrence of kind F is a datum
coupon, the folds of list `1` are table entries), Lemmas 14.22 and 14.37 (the entry program).

From a catalogue of the coupons of the datum (`Catalogue`), an embedding of its coupons into the coupons of a
signature that keeps the indices (the datum coupons come first in the signature of a record datum), and a finite
list of labels of list `1`, the node tables of the compilation are (`catalogueTables`):

* `listOne l`: `l` is one of the labels of list `1`;
* `occOf l u v`: the coupon of the key `occ l u v`, if it is in the catalogue;
* `occNode l w`: the coupon of the key `occ l [] w` (a coupon node is a state on its port word);
* `listOneNode`: the identity of the empty word. In the route no coupon node of a terminal state has a label of
  list `1` (the strips and COPY of the strands occur inside island owners), so this expression is never read;
* `readLetter`, `freshFlags`: the datum letter of a letter and the fresh pieces of the targets of the tables of list
  `1`, given;
* `decoder`: no label (the decoders are added by `NodeTables.withDecoders`).

Their programs (`catalogueTablePrograms`) are fixed finite tables (`fixedFiniteValueTableProgram`) and constants, and
the readers of the fresh outputs (`freshTokensProgram`) from programs of the letters and of the flags; the words of the
occurrences have at most `occBound` letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
  SymPlGH.Record.Direct.CompileProg


namespace Catalogue

variable {K : Type} (cat : Catalogue K)

/-- The largest number of letters of a word of an occurrence of the catalogue. -/
def occBound : ℕ := (cat.occKeys.map fun p => max p.2.1.length p.2.2.length).foldr max 0

/-- Every member of a list of naturals is at most its maximum. -/
theorem le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- The two words of an occurrence key of the catalogue have length at most the occurrence bound. -/
theorem le_occBound {l : ℕ} {u v : Word} (h : CouponKey.occ l u v ∈ cat.keys) :
    u.length ≤ cat.occBound ∧ v.length ≤ cat.occBound := by
  have hm : max u.length v.length ∈ cat.occKeys.map fun p => max p.2.1.length p.2.2.length :=
    List.mem_map.mpr ⟨(l, (u, v)), (cat.mem_occKeys l u v).mpr h, rfl⟩
  have hle := le_foldr_max hm
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

end Catalogue

variable {n : ℕ} {S : CouponSignature n} {K : Type} (cat : Catalogue K) (idx : Fin cat.coupons → Fin S.coupons)
  (listOneLabels : List ℕ) (readLetter : Letter → Fin n) (freshFlags : ℕ → ℕ → ℕ → List Bool)

/-- **The node tables of the compilation from a catalogue** (for Lemma 14.13). -/
def catalogueTables : NodeTables S where
  listOne l := decide (l ∈ listOneLabels)
  occOf l u v := (cat.occOf l u v).map idx
  occNode l w := (cat.occOf l [] w).map idx
  listOneNode _ _ _ _ := .identity (0, false)
  readLetter := readLetter
  freshFlags := freshFlags

variable (hidx : ∀ k, (idx k).val = k.val)

include hidx in
/-- The occurrences of the catalogue tables are those of the catalogue. -/
theorem catalogueTables_occOf_val (l : ℕ) (u v : Word) :
    ((catalogueTables cat idx listOneLabels readLetter freshFlags).occOf l u v).map Fin.val =
      (cat.occOf l u v).map Fin.val := by
  simp only [catalogueTables, Option.map_map]
  cases cat.occOf l u v <;> simp [hidx]

/-- The occurrence program of the node tables: the label and the input and output words to the coupon. -/
def catalogueOccOfProgram : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB (prodBitEncoding RB RB))
    (optionBitEncoding NB) := cat.occOfProgram

/-- The occurrence program of the coupon nodes: the label and the port word to the coupon of `occ l [] w`. -/
def catalogueOccNodeProgram : Program (ℕ × Word) (Option ℕ) (prodBitEncoding NB RB) (optionBitEncoding NB) :=
  cat.occOfProgram.comp ((projectFirst NB RB).fanout ((constant (prodBitEncoding NB RB) RB []).fanout
    (projectSecond NB RB)))

variable (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (readLetter x).val)
  (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
  (flags_run : ∀ l ss ts, flagsP.run (l, (ss, ts)) = freshFlags l ss.length ts.length)

include hidx letter_run flags_run in
/-- **The programs of the node tables from a catalogue** (Section 14): fixed finite tables and constants, and the
readers of the fresh outputs from the programs of the letters and of the flags; the words of the occurrences have at
most `max 1 occBound` letters. -/
def catalogueTablePrograms :
    NodeTablePrograms (catalogueTables cat idx listOneLabels readLetter freshFlags) (max 1 cat.occBound) where
  occBound l u v h := by
    simp only [catalogueTables, ne_eq, Option.map_eq_none_iff] at h
    unfold Catalogue.occOf at h
    split_ifs at h with hm
    · exact ⟨(cat.le_occBound hm).1.trans (le_max_right _ _), (cat.le_occBound hm).2.trans (le_max_right _ _)⟩
    · exact absurd rfl h
  occNodeBound l w h := by
    simp only [catalogueTables, ne_eq, Option.map_eq_none_iff] at h
    unfold Catalogue.occOf at h
    split_ifs at h with hm
    · exact (cat.le_occBound hm).2.trans (le_max_right _ _)
    · exact absurd rfl h
  listOne := fixedFiniteValueTableProgram _ _ listOneLabels (fun _ => true) false
  listOne_run l := by
    simp only [catalogueTables]
    by_cases h : l ∈ listOneLabels
    · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ h]
      simp [h]
    · rw [fixedFiniteValueTableProgram_run, List.idxOf_eq_length h]
      simp [h]
  occOf := catalogueOccOfProgram cat
  occOf_run l u v := by
    rw [catalogueOccOfProgram, cat.occOfProgram_run,
      catalogueTables_occOf_val cat idx listOneLabels readLetter freshFlags hidx]
  occNode := catalogueOccNodeProgram cat
  occNode_run l w := by
    rw [catalogueOccNodeProgram, Program.comp_run, Program.fanout_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run, cat.occOfProgram_run]
    have := catalogueTables_occOf_val cat idx listOneLabels readLetter freshFlags hidx l [] w
    simpa [catalogueTables] using this.symm
  listOneNode := constant _ _ (CExpr.identity (S := S) (0, false)).tokens
  listOneNode_run _ _ _ _ := rfl
  freshTokens := freshTokensProgram (max 1 cat.occBound) letterP flagsP
  freshTokens_run ws l s t :=
    freshTokensProgram_run (le_max_left 1 _) (catalogueTables cat idx listOneLabels readLetter freshFlags) letterP
      letter_run flagsP flags_run ws l s t
  decoder := constant _ _ false
  decoder_run _ := rfl
  readLetter := letterP
  readLetter_run := letter_run
  inTokens := constant _ _ none
  inTokens_run ws l s t := by
    rw [constant_run, inReadOf_eq_none fun _ _ b hb => by simp [catalogueTables] at hb]
    rfl

end SymPlGH.Record.Direct
