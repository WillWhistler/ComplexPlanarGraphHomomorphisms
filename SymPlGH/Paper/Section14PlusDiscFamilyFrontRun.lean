module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSeg

/-! # Reading the target segment of a child in the final disc

The target of a child stays contiguous through seams, wraps and either
order of an end cup. The index of a letter within that child can itself
have been moved by an insertion history.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" d:arg => flatten Cat ws (Disc.term (𝐊) d)
local notation "𝔻" => Disc Letter (Piece P)

variable {G F : 𝔻} {path : List Step} {i : ℕ}

theorem FrontSeg.get (hs : FrontSeg (𝐊) G path F i)
    (hv : G.Valid (𝐊)) (hd : PartsDen Cat ws (G.term (𝐊))) (o j : ℕ) (hj : j < (F.front (𝐊)).length) :
    (runTgt (𝐖) (𝐅 G) o)[i+j]? = (runTgt (𝐖) (𝐅 F) (compressedBase (𝐅 G) path o))[j]? := by
  induction hs generalizing o with
  | self => simp only [Nat.zero_add, compressedBase]
  | @left a F q i p b h ih =>
    have ha : FamDiscAt (cupFrame p a b) [.tens_l] a := .body (.disc .self)
    have hlt : i+j < (a.front (𝐊)).length := lt_of_lt_of_le (Nat.add_lt_add_left hj i) h.bound
    simp only [cupFrame, Disc.term, Body.term, flatten, compressedBase, runTgt]
    rw [List.getElem?_append_left (by rw [ha.front_length hv hd]; exact hlt)]
    exact ih (ha.valid hv) (ha.partsDen hd) _ hj
  | @right b F q i p a h ih =>
    have ha : FamDiscAt (cupFrame p a b) [.tens_l] a := .body (.disc .self)
    have hb : FamDiscAt (cupFrame p a b) [.tens_r, .tens_l] b := .body (.discR (.disc .self))
    have hlt : i+j < (b.front (𝐊)).length := lt_of_lt_of_le (Nat.add_lt_add_left hj i) h.bound
    simp only [cupFrame, Disc.term, Body.term, flatten, compressedBase, runTgt]
    rw [Nat.add_assoc _ i j, List.getElem?_append_right (by rw [ha.front_length hv hd]; omega),
      ha.front_length hv hd, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hb.front_length hv hd]; exact hlt)]
    exact ih (hb.valid hv) (hb.partsDen hd) _ hj
  | @seam a F q i p l h ih =>
    have ha : FamDiscAt (.local p (some l) (.disc a .nil)) [.compR, .tens_l] a := .bodyL (.disc .self)
    have hlt : i+j < (a.front (𝐊)).length := lt_of_lt_of_le (Nat.add_lt_add_left hj i) h.bound
    simp only [Disc.term, Body.term, flatten, compressedBase, runTgt]
    rw [List.getElem?_append_left (by rw [ha.front_length hv hd]; exact hlt)]
    exact ih (ha.valid hv) (ha.partsDen hd) _ hj
  | @wrap a F q i p Y l h ih =>
    have ha : FamDiscAt (.wrap p Y l a) [.compR, .compR, .tens_r, .tens_l] a := .wrap .self
    have hY : Cat.Listed Y :=
      partsDen_ident_iff.mp (partsDen_tensor_iff.mp (partsDen_comp_iff.mp (partsDen_comp_iff.mp hd).2).2).1
    have hlt : i+j < (a.front (𝐊)).length := lt_of_lt_of_le (Nat.add_lt_add_left hj i) h.bound
    simp only [Disc.term, flatten, compressedBase, runTgt]
    rw [Nat.add_assoc _ i j, List.getElem?_append_right (by rw [bandIds_tgt Cat ws Y hY]; omega),
      bandIds_tgt Cat ws Y hY, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [ha.front_length hv hd]; exact hlt)]
    exact ih (ha.valid hv) (ha.partsDen hd) _ hj

variable {a m : ℕ} {σ τ : ℕ → ℕ}

theorem FrontSeg.get_on (hs : FrontSeg (𝐊) G path F i)
    (hv : G.Valid (𝐊)) (hd : PartsDen Cat ws (G.term (𝐊))) (o : ℕ)
    (he : ∀ j < m, τ (a+j) = i + σ j) (hb : ∀ j < m, σ j < (F.front (𝐊)).length) :
    ∀ j < m, (runTgt (𝐖) (𝐅 G) o)[τ (a+j)]? =
      (runTgt (𝐖) (𝐅 F) (compressedBase (𝐅 G) path o))[σ j]? := by
  intro j hj
  rw [he j hj, hs.get hv hd o _ (hb j hj)]

/-- The middle condition in the ports half of a rotation. A successful child
lookup supplies the bound on its shifted position. -/
theorem FrontSeg.get_fst_on (hs : FrontSeg (𝐊) G path F i)
    (hv : G.Valid (𝐊)) (hd : PartsDen Cat ws (G.term (𝐊))) (o : ℕ)
    (he : ∀ j < m, τ (a+j) = i + σ j) :
    ∀ j < m, ∀ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐅 G) path o))[σ j]?).map Prod.fst = some z →
      ((runTgt (𝐖) (𝐅 G) o).map Prod.fst)[τ (a+j)]? = some z := by
  intro j hj z hz
  obtain ⟨x,hx,-⟩ := Option.map_eq_some_iff.mp hz
  have hb := (List.getElem?_eq_some_iff.mp hx).1
  rw [hs.fam.front_length hv hd] at hb
  rw [List.getElem?_map, he j hj, hs.get hv hd o _ hb]
  exact hz


end SymPlGH.Paper.Section14Composite
