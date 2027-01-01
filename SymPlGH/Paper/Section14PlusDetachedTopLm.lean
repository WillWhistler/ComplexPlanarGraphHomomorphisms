module

public import SymPlGH.Paper.Section14PlusDetachedTopHist
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDetachedLetterEs

/-!
# The letter map at the entries of one letter (Section 14.10, Lemma 14.47)

A root entry of one letter `(oT, p)` with the offsets `dl, dp` takes the letter to the letter `dp` of the leaf `dl`
after the first leaf of its part (`Record.letterMapD'_oneLetter`). The entries of a node under a path, with that path
removed (`stripE`), are entries under it (`stripE_under`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-- **An entry under the path `pre` at the position `[]`, with `pre` removed.** -/
def stripE (pre : List Step) (e : LetterEntry) : Option LetterEntry :=
  if e.1 = [] ∧ e.2.2.1.take pre.length = pre then some ([], e.2.1, (e.2.2.1.drop pre.length, e.2.2.2)) else none

theorem stripE_under {pre : List Step} {E : List LetterEntry} {e : LetterEntry} (h : e ∈ E.filterMap (stripE pre)) :
    UnderE pre e E := by
  obtain ⟨e0, he0, hs⟩ := List.mem_filterMap.mp h
  unfold stripE at hs
  split_ifs at hs with hc
  cases hs
  refine ⟨e0, he0, ?_, rfl, rfl⟩
  rw [hc.1]
  simp only [List.nil_append]
  conv_lhs => rw [← List.take_append_drop pre.length e0.2.2.1, hc.2]

theorem mem_stripE {pre p : List Step} {E : List LetterEntry} {e0 : LetterEntry} (he0 : e0 ∈ E) (h1 : e0.1 = [])
    (h2 : e0.2.2.1 = pre ++ p) : (([] : List Step), e0.2.1, (p, e0.2.2.2)) ∈ E.filterMap (stripE pre) := by
  refine List.mem_filterMap.mpr ⟨e0, he0, ?_⟩
  unfold stripE
  rw [if_pos ⟨h1, by rw [h2]; simp⟩, h2]
  simp

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))

variable {Cat K r leg cands ext extMap} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- **The letter map at a root entry of one letter.** -/
theorem Record.letterMapD'_oneLetter (c : CExpr P.R.signature)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    {e0 : LetterEntry} (he0 : e0 ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1) {x : ℕ × ℕ} {dl dp : ℕ}
    (hk : e0.2.2.2 = (x.1, .ext rotOneTag [x.2, dl, dp])) :
    Record.letterMapD' Cat K r leg cands ext extMap c x =
      (compressedBase c (e0.1 ++ e0.2.2.1) 0 + dl, dp) := by
  apply letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext c hap he0
  unfold letterAtEntry
  rw [hk]
  dsimp only
  rw [hmap1]
  simp [extMapOne]

end SymPlGH.Paper.Section14Composite
