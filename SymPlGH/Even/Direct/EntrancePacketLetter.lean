module

public import SymPlGH.Even.Direct.EntranceLetter
public import SymPlGH.Even.Direct.ActualTable

/-!
# Entrance letters: actual packets as letters of the replay table

Lemma 14.13 (Lemma 14.13).
An entrance letter is the data of one old letter over a field `K'` receiving the field of the
datum by `ι`: its physical word with its fixed port currents, orthonormal coordinates in `K'`,
the blocks of the passages of both strands, with the range projection and the crossings of both
strands through both orientations placed up to nonzero scalars, and the magic laws of the
blocks.

* `EntranceLetter`: this data.
* `EntranceLetter.actualLetter`: an entrance letter recorded at the letter `x` of a replay table
  (dimension, word, coordinates, blocks and mates) makes `x` an `ActualLetter`.
* `NativeMarkedSourcePacket.entranceLetter`: every packet whose cut has coordinates in `K'` is an
  entrance letter, the dual orientation being read on the genuine dual cut with the mate
  passages (Theorem 14.1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K')

/-- The blocks of an oriented letter: the dual orientation carries the mates (Theorem 14.1). -/
def orientedPass (pass : ℕ → ℕ → ℕ → ℕ → K') (o : Bool) (j i a b : ℕ) : K' :=
  if o then pass i j b a else pass j i a b

/-- **An entrance letter** (Theorem 14.1): an old letter over `K'`, with the fixed current word
of its physical word. -/
structure EntranceLetter where
  fine : List Bool
  current : List R.PortCurrent
  currentLength : current.length = fine.length
  dim : ℕ
  embed : ℕ → List (Fin q ⊕ Fin q) → K'
  pass : Bool → ℕ → ℕ → ℕ → ℕ → K'
  isometry : ∀ a b, a < dim → b < dim → ∑ c : Fin fine.length → Fin q ⊕ Fin q,
    star (embed a (List.ofFn c)) * embed b (List.ofFn c) = if a = b then 1 else 0
  projection : ∃ c : K', c ≠ 0 ∧ ∃ G : MarkedRectangularOperator R fine.get fine.get
      (currentAt R current) (currentAt R current),
    ∀ y z, ι (G.table y z) = c * ∑ a : Fin dim, embed a (List.ofFn y) * star (embed a (List.ofFn z))
  crossing : ∀ (s o : Bool), ∃ c : K', c ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R (Fin.cons s (orFine (fun _ => fine) (0, o)).get)
        (Fin.snoc (orFine (fun _ => fine) (0, o)).get s)
        (Fin.cons 0 (currentAt R (orCurrent R (fun _ => current) (0, o))))
        (Fin.snoc (currentAt R (orCurrent R (fun _ => current) (0, o))) 0),
      ∀ (j i : Fin q) a b, a < dim → b < dim →
        orientedPass (pass s) o j i a b = c * ∑ y : Fin (orFine (fun _ => fine) (0, o)).length → Fin q ⊕ Fin q,
          ∑ z : Fin (orFine (fun _ => fine) (0, o)).length → Fin q ⊕ Fin q,
            star (orEmbed (fun _ => embed) (0, o) a (List.ofFn y)) *
              ι (G.table (Fin.snoc y (strandColour s j)) (Fin.cons (strandColour s i) z)) *
                orEmbed (fun _ => embed) (0, o) b (List.ofFn z)
  magic : ∀ s, MagicBlocks (fun _ => dim) [0] q (fun _ => pass s)

variable {R ι}

/-- **An entrance letter makes its table letter actual** (Theorem 14.1): if the letter `x` of
the table `T` has the dimension, word and coordinates of `L`, its blocks are those of `L` and
its dual blocks the mates, then `x` is an actual letter of `T`. -/
theorem EntranceLetter.actualLetter (L : EntranceLetter R ι) (T : ReplayTable K')
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (current : ℕ → List R.PortCurrent)
    (x : ℕ) (hdim : T.old.dim x = L.dim) (hfine : fine x = L.fine) (hembed : embed x = L.embed)
    (hcurrent : current x = L.current)
    (hpass : ∀ s o j i a b, T.pass s (x, o) j i a b = orientedPass (L.pass s) o j i a b) :
    ActualLetter R ι T fine embed current x := by
  have orF : ∀ o, orFine fine (x, o) = orFine (fun _ => L.fine) (0, o) := fun o => by
    simp [orFine, hfine]
  have orE : ∀ o, orEmbed embed (x, o) = orEmbed (fun _ => L.embed) (0, o) := fun o => by
    funext a c
    simp [orEmbed, hembed]
  have orC : ∀ o, orCurrent R current (x, o) = orCurrent R (fun _ => L.current) (0, o) := fun o => by
    simp [orCurrent, hcurrent]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcurrent, hfine]
    exact L.currentLength
  · rw [hdim, hfine, hembed]
    exact L.isometry
  · rw [hdim, hfine, hembed, hcurrent]
    exact L.projection
  · intro s o
    rw [hdim, orF, orE, orC]
    obtain ⟨c, hc, G, read⟩ := L.crossing s o
    refine ⟨c, hc, G, fun j i a b ha hb => ?_⟩
    rw [hpass]
    simpa using read j i a b ha hb
  · intro s j i a b
    rw [hpass, hpass]
    simp [orientedPass]

section Packet

variable {n d : ℕ} {embed : P.field.K →+* ℂ} {φ : K' →+* ℂ} {X U : Type} [Fintype X] [DecidableEq X]
  {lc rc : Fin q ↪ Fin q ⊕ Fin q}
  {source : U → PlacedCheckerboardSource (P := P) (I := Fin q) R false true lc rc embed}
  {a₀ b₀ : U} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- The passage of the strand of the shore `s` through a packet. -/
def packetPassage (A : NativeMarkedSourcePacket source a₀ b₀ u p X) :
    (s : Bool) → NativePacketPassage A.cut s (if s then rc else lc)
  | false => A.left
  | true => A.right

omit [Fintype X] [DecidableEq X] in
/-- An entry of a function is the entry of its list. -/
theorem list_get_ofFn (k : Fin n) : u k = (List.ofFn u).get (Fin.cast List.length_ofFn.symm k) := by
  simp

omit [Fintype X] [DecidableEq X] in
/-- An entry of a reversed function is the entry of the reversed list. -/
theorem list_get_reverse_ofFn (k : Fin n) :
    (u ∘ Fin.rev) k = (List.ofFn u).reverse.get (Fin.cast (by simp) k) := by
  simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast, List.getElem_reverse, List.length_ofFn,
    List.getElem_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

omit [Fintype X] [DecidableEq X] in
/-- The current at an index of a list of currents is the current there. -/
theorem currentAt_ofFn {m : ℕ} (i : Fin m) (hi : i.val < n) : currentAt R (List.ofFn p) i = p ⟨i.val, hi⟩ := by
  unfold currentAt
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

omit [Fintype X] [DecidableEq X] in
/-- The current at an index of the reversed negated list is the negated mirrored current. -/
theorem currentAt_reverse_ofFn {m : ℕ} (i : Fin m) (hi : i.val < n) :
    currentAt R (((List.ofFn p).map Neg.neg).reverse) i = -p (Fin.rev ⟨i.val, hi⟩) := by
  unfold currentAt
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map, List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

variable (ι) in
/-- **A packet is an entrance letter** (Theorem 14.1): coordinates `E` in `K'` of its cut,
numbered by `eX`, give orthonormal coordinates of the letter on its physical word; the blocks of
both passages, the range projection and the crossings of both orientations (the dual
orientation on the genuine dual cut, with the mate passages) are read from the placed gadgets
of the packet. -/
def NativeMarkedSourcePacket.entranceLetter (A : NativeMarkedSourcePacket source a₀ b₀ u p X)
    (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z) (eX : X ≃ Fin d)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = A.cut.chart y a)
    (hl : ∀ j, lc j = Sum.inl j) (hr : ∀ j, rc j = Sum.inr j) : EntranceLetter R ι where
  fine := List.ofFn u
  current := List.ofFn p
  currentLength := by simp
  dim := d
  embed := listChart eX E
  pass s := numberedEntry ι eX (packetPassage A s) E
  isometry := isometry_listChart starMap eX E read _ List.length_ofFn
  projection := projection_listChart ι starMap hι eX E read _ List.length_ofFn list_get_ofFn _
    (fun k => (currentAt_ofFn _ k.isLt).symm)
  crossing s o := by
    have hcol : ∀ j, (if s then rc else lc) j = strandColour s j := by
      intro j
      cases s
      · exact hl j
      · exact hr j
    cases o
    · obtain ⟨c, hc, G, e⟩ := crossing_numberedEntry ι eX (packetPassage A s) E (List.ofFn u)
        List.length_ofFn list_get_ofFn (currentAt R (List.ofFn p)) (fun k => (currentAt_ofFn _ k.isLt).symm)
        (strandColour s) hcol
      exact ⟨c, hc, G, fun j i a b ha hb => e j i a b ha hb⟩
    · obtain ⟨c, hc, G, e⟩ := crossing_numberedEntry ι eX (packetPassage A s).mate (dualChart E)
        (List.ofFn u).reverse (by simp) list_get_reverse_ofFn
        (currentAt R (((List.ofFn p).map Neg.neg).reverse))
        (fun k => (currentAt_reverse_ofFn _ k.isLt).symm) (strandColour s) hcol
      refine ⟨c, hc, G, fun j i a b ha hb => ?_⟩
      show numberedEntry ι eX (packetPassage A s) E i j b a = _
      rw [← numberedEntry_mate ι starMap hι eX (packetPassage A s) E read j i a b, e j i a b ha hb]
      simp only [listChart_dualChart]
      rfl
  magic s := magic_numberedEntry ι starMap hι eX (packetPassage A s) E read

end Packet

end SymPlGH.Record.Direct
