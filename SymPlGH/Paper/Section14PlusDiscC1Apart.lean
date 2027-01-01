module

public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot
public import SymPlGH.Paper.Section14PlusDiscRotateApart
public import SymPlGH.Paper.Section14PlusDetachedLetterEs
public import SymPlGH.Paper.Section14PlusDiscFamilyBendInv
public import SymPlGH.Paper.Section14PlusC1CupRows
public import SymPlGH.Paper.Section14PlusDiscRotExt

/-!
# The letter entries of the root apart, for the entries of the nodes read at their own (Section 14.10, Lemma 14.47)

The letter map of `D⁺` reads the entries of the maps of rotated forms, rotations, closings and detached trees
(`Record.c1Ext`) by a map `g` that reads every entry of one letter (`rotOneTag`) as `extMapOne` (such as `extMapAll`).
The letters an entry of a part read by `g` covers are those at which `g` gives a letter (`c1ExtCov`); so `g` reads only
covered letters (`c1_hext`), and an entry of one letter covers its letter only (`c1_cov_one`). Then the entries of the
rotations, closings and detached trees are apart in the leaves of their expansions, and with those of the maps of
rotated forms (`hrotMap`) the entries of `Record.c1Ext` are (`c1Ext_extApart`), so the entries of the root are pairwise
apart (`c1_root_apart`), the premise `hap` of the letter map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

/-- **The letters covered by an entry of a part read by `g`**: those at which `g` gives a letter. -/
def c1ExtCov (g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (o tag : ℕ) (args : List ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ base y, g base o tag args x = some y

/-- **The map reads only covered letters.** -/
theorem c1_hext (g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    ∀ base o tag args x y, g base o tag args x = some y → c1ExtCov g o tag args x :=
  fun base _ _ _ _ y h => ⟨base, y, h⟩

/-- **An entry of one letter covers its letter only**, where `g` reads the entries of one letter as `extMapOne`. -/
theorem c1_cov_one {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hone : ∀ base oT args x, g base oT rotOneTag args x = extMapOne base oT rotOneTag args x) :
    ∀ o p dl dp x, c1ExtCov g o rotOneTag [p, dl, dp] x → x = (o, p) := by
  rintro o p dl dp x ⟨base, y, h⟩
  rw [hone] at h
  unfold extMapOne at h
  split_ifs at h with hc
  · simpa using hc.2

/-- `extMapAll` reads the entries of one letter as `extMapOne`. -/
theorem extMapAll_hone (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) :
    ∀ base oT args x, extMapAll rotateM closeM detachedM base oT rotOneTag args x = extMapOne base oT rotOneTag args x :=
  fun base oT args x => extMapAll_one rotateM closeM detachedM base oT args x

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable {Cat K r leg cands}

set_option maxHeartbeats 4000000 in
/-- **The entries of `Record.c1Ext` are apart in the leaves of the expansion of their node** (`ExtApart`), from those of
the maps of rotated forms (`hrotMap`). -/
theorem c1Ext_extApart {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hone : ∀ base oT args x, g base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    (hrotMap : ∀ (i o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
      (hi : i < r.exprs.length) (tR tL j k : ℕ), r.exprs[i] = .rotMap tR tL j k →
      (r.plusAt Cat (rleg) K i).isSome →
      (∀ a p, WrapChild r.exprs[i] a p →
        Inv3 (c1ExtCov g) (sub a p) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a))) →
      InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r leg cands (rotSidesEntries Cat r.program) i o sub).1 o
          (leafCount (Record.xAt Cat K r i)) ∧
        InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r leg cands (rotSidesEntries Cat r.program) i o sub).2 o
          (leafCount (Record.xAt Cat K r i))) :
    ExtApart Cat K r (c1ExtCov g) (Record.c1Ext Cat K r leg cands) := by
  intro i o sub hi hk hs hsub
  have hcov := c1_cov_one hone
  have hget : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  cases he : r.exprs[i] with
  | rotMap tR tL j k =>
      have := hrotMap i o sub hi tR tL j k he hs hsub
      simpa [Record.c1Ext, Record.rotExtLetterEs, hget, he] using this
  | rotate a k =>
      have := Record.rotateLetterEs_apart (Cat := Cat) (K := K) (r := r) hcov o hi he hs sub hsub
      simpa [Record.c1Ext, Record.rotExtLetterEs, hget, he] using this
  | close a n p =>
      have := Record.closeLetterEs_apart (Cat := Cat) (K := K) (r := r) hcov o hi he hs sub hsub
      simpa [Record.c1Ext, Record.rotExtLetterEs, hget, he] using this
  | detached t w =>
      have := Record.detachedLetterEs_apart (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) hcov i o sub
      simpa [Record.c1Ext, Record.rotExtLetterEs, hget, he] using this
  | _ => rw [he] at hk; cases hk

/-- **The entries of the root are pairwise apart** for `Record.c1Ext` read by `g` (the premise `hap` of the letter map),
from the entries of the maps of rotated forms. -/
theorem c1_root_apart {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
    (hone : ∀ base oT args x, g base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    (hrotMap : ∀ (i o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
      (hi : i < r.exprs.length) (tR tL j k : ℕ), r.exprs[i] = .rotMap tR tL j k →
      (r.plusAt Cat (rleg) K i).isSome →
      (∀ a p, WrapChild r.exprs[i] a p →
        Inv3 (c1ExtCov g) (sub a p) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a))) →
      InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r leg cands (rotSidesEntries Cat r.program) i o sub).1 o
          (leafCount (Record.xAt Cat K r i)) ∧
        InvL (c1ExtCov g) (Record.rotMapLetterEs Cat K r leg cands (rotSidesEntries Cat r.program) i o sub).2 o
          (leafCount (Record.xAt Cat K r i)))
    (hroot : r.rootNode < r.exprs.length) (hs : (r.plusAt Cat (rleg) K r.rootNode).isSome) :
    (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) r.rootNode 0).1.Pairwise
      (CoverApart (c1ExtCov g)) :=
  letterEs'_root_apart Cat K r leg cands (c1ExtCov g) _ (c1Ext_extApart hone hrotMap)
    (fun i o a k hi heq hs' ih => letterEs'_apart_bend (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands)
      (extCov := c1ExtCov g) _ i o a k hi heq hs' ih) hroot hs

end SymPlGH.Paper.Section14Composite
