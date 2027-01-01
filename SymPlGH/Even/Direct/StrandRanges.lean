module

public import SymPlGH.Even.Direct.RangeMaps
public import SymPlGH.Even.Direct.ActualMaps
public import SymPlGH.Even.Direct.CornerLaws
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The passage of a strand through a word, placed on the ranges

Theorem 14.1 (the passage of a strand through a letter is realised by
an actual placed crossing; the passage through a word is the ordered composite of the passages through its
letters). In the coordinates of the table, the strands included (`tableRailFine`, `tableRailEmbed`,
`tableRailCurrent`), the crossing of the strand `A_s` with an actual old letter is placed on the ranges with the
blocks of the passage as its coordinate matrix (`ActualLetter.crossingRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'}

section Rail

variable (Lb : PhysicalLabels) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K')
  (current : ℕ → List R.PortCurrent)

/-- The rail fine word of a letter other than the strands is its fine word. -/
theorem tableRailFine_of_ne {x : ℕ} (xL : x ≠ Lb.strandL) (xR : x ≠ Lb.strandR) : tableRailFine Lb fine x = fine x := by
  simp [tableRailFine, xL, xR]

omit [StarRing K'] in
/-- The rail embedding of a letter other than the strands is its embedding. -/
theorem tableRailEmbed_of_ne {x : ℕ} (xL : x ≠ Lb.strandL) (xR : x ≠ Lb.strandR) :
    tableRailEmbed Lb embed x = embed x := by
  funext j w
  simp [tableRailEmbed, xL, xR]

/-- The rail current of a letter other than the strands is its current. -/
theorem tableRailCurrent_of_ne {x : ℕ} (xL : x ≠ Lb.strandL) (xR : x ≠ Lb.strandR) :
    tableRailCurrent R Lb current x = current x := by
  simp [tableRailCurrent, xL, xR]

/-- The rail fine word of a strand letter is its side. -/
theorem tableRailFine_strand (hLR : Lb.strandL ≠ Lb.strandR) (s : Bool) :
    tableRailFine Lb fine (Lb.strand s) = [s] := by
  cases s <;> simp [tableRailFine, PhysicalLabels.strand, hLR.symm]

/-- The rail current of a strand letter is zero. -/
theorem tableRailCurrent_strand (s : Bool) : tableRailCurrent R Lb current (Lb.strand s) = [0] := by
  cases s <;> simp [tableRailCurrent, PhysicalLabels.strand]

omit [StarRing K'] in
/-- The rail embedding of a strand letter at one colour is the indicator of the strand colour. -/
theorem tableRailEmbed_strand (hLR : Lb.strandL ≠ Lb.strandR) (s : Bool) (j : ℕ) (c : (Fin q ⊕ Fin q)) :
    tableRailEmbed Lb embed (Lb.strand s) j [c] = if ∃ h : j < q, c = strandColour s ⟨j, h⟩ then 1 else 0 := by
  cases s <;> simp [tableRailEmbed, PhysicalLabels.strand, hLR.symm]

end Rail

/-- A valid assignment of a two-letter word is a pair below the dimensions. -/
theorem valid_pair_split {dim : ℕ → ℕ} {p₁ p₂ : Letter} {l : List ℕ} (h : Valid dim [p₁, p₂] l) :
    ∃ a b, l = [a, b] ∧ a < dim p₁.1 ∧ b < dim p₂.1 :=
  valid_pair h

/-- The list of a snoc is the list followed by the new entry. -/
theorem ofFn_snoc' {α : Type} {n : ℕ} (y : Fin n → α) (c : α) :
    List.ofFn (Fin.snoc y c : Fin (n + 1) → α) = List.ofFn y ++ [c] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- A sum over one-letter colourings is a sum over colours. -/
theorem sum_fin_one_ofFn {α M : Type} [Fintype α] [AddCommMonoid M] (F : List α → M) :
    ∑ y : Fin 1 → α, F (List.ofFn y) = ∑ c : α, F [c] :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun y => by
    congr 1

/-- A sum over the colourings of a word of length `n + 1`, split at its last colour. -/
theorem sum_ofFn_snoc {α M : Type} [Fintype α] [AddCommMonoid M] {m n : ℕ} (h : m = n + 1) (F : List α → M) :
    ∑ y : Fin m → α, F (List.ofFn y) = ∑ y : Fin n → α, ∑ c : α, F (List.ofFn (Fin.snoc y c : Fin (n + 1) → α)) := by
  rw [sum_ofFn_length h F, sum_ofFn_append n 1 F]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_fin_one_ofFn (fun L => F (List.ofFn y ++ L))]
  exact Finset.sum_congr rfl fun c _ => by rw [ofFn_snoc']

/-- A sum over the colourings of a word of length `1 + n`, split at its first colour. -/
theorem sum_ofFn_cons {α M : Type} [Fintype α] [AddCommMonoid M] {m n : ℕ} (h : m = 1 + n) (F : List α → M) :
    ∑ y : Fin m → α, F (List.ofFn y) = ∑ c : α, ∑ y : Fin n → α, F (List.ofFn (Fin.cons c y : Fin (n + 1) → α)) := by
  rw [sum_ofFn_length h F, sum_ofFn_append 1 n F, sum_fin_one_ofFn (fun L => ∑ y : Fin n → α, F (L ++ List.ofFn y))]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by rw [List.ofFn_cons]; rfl

/-- The coordinate matrix of the crossing of the strand `A_s` with an oriented letter `a`: at the output `[b, j]` (the
letter, then the strand) and the input `[i, b']` (the strand, then the letter), the block `h^a_(j i)(b, b')`. -/
def crossMatrix (T : ReplayTable K') (s : Bool) (a : Letter) (o i : List ℕ) : K' :=
  T.pass s a (o.getD 1 0) (i.getD 0 0) (o.getD 0 0) (i.getD 1 0)

/-- **The crossing of a strand with an actual letter is placed on the ranges** (Theorem 14.1): read between the
range projections of `[A_s] [a]` and `[a] [A_s]`, the actual crossing has the blocks of the passage of `A_s` through
`a` as its coordinate matrix. -/
theorem ActualLetter.crossingRange {T : ReplayTable K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
    {current : ℕ → List R.PortCurrent} {x : ℕ} (hx : ActualLetter R ι T fine embed current x)
    (old : x ∈ T.oldLetters) (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s o : Bool)
    (hU : RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [(T.L.strand s, false), (x, o)] [(T.L.strand s, false), (x, o)]
      (fun o i => if o = i then 1 else 0))
    (hV : RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [(x, o), (T.L.strand s, false)] [(x, o), (T.L.strand s, false)]
      (fun o i => if o = i then 1 else 0)) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [(T.L.strand s, false), (x, o)] [(x, o), (T.L.strand s, false)] (crossMatrix T s (x, o)) := by
  have xL : x ≠ T.L.strandL := fun h => T.physicalLetters.1 (h ▸ old)
  have xR : x ≠ T.L.strandR := fun h => T.physicalLetters.2.1 (h ▸ old)
  have orF : orFine (tableRailFine T.L fine) (x, o) = orFine fine (x, o) := by
    simp [orFine, tableRailFine_of_ne T.L fine xL xR]
  have orE : orEmbed (tableRailEmbed T.L embed) (x, o) = orEmbed embed (x, o) := by
    funext a w
    simp [orEmbed, tableRailEmbed_of_ne T.L embed xL xR]
  have orC : orCurrent R (tableRailCurrent R T.L current) (x, o) = orCurrent R current (x, o) := by
    simp [orCurrent, tableRailCurrent_of_ne T.L current xL xR]
  have sF : orFine (tableRailFine T.L fine) (T.L.strand s, false) = [s] := by
    simp [orFine, tableRailFine_strand T.L fine hLR]
  have sC : orCurrent R (tableRailCurrent R T.L current) (T.L.strand s, false) = [0] := by
    simp [orCurrent, tableRailCurrent_strand T.L current]
  have cLen : (orCurrent R current (x, o)).length = (orFine fine (x, o)).length := by
    cases o <;> simp [orCurrent, orFine, hx.currentLength]
  obtain ⟨c, hc, G, hG⟩ := hx.crossing s o
  have wU : wordFine (tableRailFine T.L fine) [(T.L.strand s, false), (x, o)] =
      List.ofFn (Fin.cons s (orFine fine (x, o)).get : Fin ((orFine fine (x, o)).length + 1) → Bool) := by
    rw [List.ofFn_cons, List.ofFn_get]
    simp [wordFine, sF, orF]
  have wV : wordFine (tableRailFine T.L fine) [(x, o), (T.L.strand s, false)] =
      List.ofFn (Fin.snoc (orFine fine (x, o)).get s : Fin ((orFine fine (x, o)).length + 1) → Bool) := by
    rw [ofFn_snoc', List.ofFn_get]
    simp [wordFine, sF, orF]
  have cU : wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false), (x, o)] =
      List.ofFn (Fin.cons 0 (currentAt R (orCurrent R current (x, o))) :
        Fin ((orFine fine (x, o)).length + 1) → R.PortCurrent) := by
    rw [List.ofFn_cons, ofFn_currentAt_eq _ cLen]
    simp [wordCurrent, sC, orC]
  have cV : wordCurrent R (tableRailCurrent R T.L current) [(x, o), (T.L.strand s, false)] =
      List.ofFn (Fin.snoc (currentAt R (orCurrent R current (x, o))) 0 :
        Fin ((orFine fine (x, o)).length + 1) → R.PortCurrent) := by
    rw [ofFn_snoc', ofFn_currentAt_eq _ cLen]
    simp [wordCurrent, sC, orC]
  have pm := PlacedMap.of_fn_operator (ι := ι) G
  rw [← wU, ← wV, ← cU, ← cV] at pm
  refine ((RangeMap.sandwich pm hU hV).smul hc).congr_valid fun o' i' vo vi => ?_
  obtain ⟨a, j, rfl, ha, hj⟩ := valid_pair_split vo
  obtain ⟨i, b, rfl, hi, hb⟩ := valid_pair_split vi
  simp only at ha hj hi hb
  rw [T.dim_old old] at ha hb
  rw [T.dim_strand s, hq] at hj hi
  have key := hG ⟨j, hj⟩ ⟨i, hi⟩ a b ha hb
  simp only [crossMatrix, List.getD_cons_succ, List.getD_cons_zero]
  rw [key]
  congr 1
  unfold compressMap
  have lV : (wordFine (tableRailFine T.L fine) [(x, o), (T.L.strand s, false)]).length =
      (orFine fine (x, o)).length + 1 := by
    rw [wV]
    simp
  have lU : (wordFine (tableRailFine T.L fine) [(T.L.strand s, false), (x, o)]).length =
      1 + (orFine fine (x, o)).length := by
    rw [wU]
    simp [Nat.add_comm]
  have eV : ∀ (y : Fin (orFine fine (x, o)).length → (Fin q ⊕ Fin q)) (cy : Fin q ⊕ Fin q),
      wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(x, o), (T.L.strand s, false)] [a, j]
        (List.ofFn (Fin.snoc y cy : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))) =
      orEmbed embed (x, o) a (List.ofFn y) * (if cy = strandColour s ⟨j, hj⟩ then 1 else 0) := by
    intro y cy
    rw [ofFn_snoc']
    have ly : (List.ofFn y).length = (orFine fine (x, o)).length := List.length_ofFn
    simp only [wordEmbed, orF, sF, List.take_left' ly, List.drop_left' ly, orE]
    simp [orEmbed, tableRailEmbed_strand T.L embed hLR, hj, wordEmbed]
  have eU : ∀ (cz : Fin q ⊕ Fin q) (z : Fin (orFine fine (x, o)).length → (Fin q ⊕ Fin q)),
      wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false), (x, o)] [i, b]
        (List.ofFn (Fin.cons cz z : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))) =
      (if cz = strandColour s ⟨i, hi⟩ then 1 else 0) * orEmbed embed (x, o) b (List.ofFn z) := by
    intro cz z
    rw [List.ofFn_cons]
    have lz : (List.ofFn z).length = (orFine fine (x, o)).length := List.length_ofFn
    simp only [wordEmbed, orF, sF, orE, List.length_singleton, List.take_one, List.drop_one, List.head?_cons,
      List.tail_cons, List.take_of_length_le (le_of_eq lz), List.drop_of_length_le (le_of_eq lz)]
    simp [orEmbed, tableRailEmbed_strand T.L embed hLR, hi]
  have inner : ∀ Y : List (Fin q ⊕ Fin q),
      (∑ z : Fin (wordFine (tableRailFine T.L fine) [(T.L.strand s, false), (x, o)]).length → (Fin q ⊕ Fin q),
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(x, o), (T.L.strand s, false)] [a, j] Y) * readTable ι G Y (List.ofFn z) * wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false), (x, o)] [i, b] (List.ofFn z)) =
      ∑ cz : (Fin q ⊕ Fin q), ∑ z : Fin (orFine fine (x, o)).length → (Fin q ⊕ Fin q),
        star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(x, o), (T.L.strand s, false)] [a, j] Y) * readTable ι G Y (List.ofFn (Fin.cons cz z : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))) *
          wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false), (x, o)] [i, b] (List.ofFn (Fin.cons cz z : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))) := fun Y => by
    have h := sum_ofFn_cons lU (fun Z => star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(x, o), (T.L.strand s, false)] [a, j] Y) * readTable ι G Y Z * wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false), (x, o)] [i, b] Z)
    simpa only using h
  rw [Finset.sum_congr rfl fun y _ => inner (List.ofFn y)]
  have outer := sum_ofFn_snoc lV (fun Y => ∑ cz : (Fin q ⊕ Fin q), ∑ z : Fin (orFine fine (x, o)).length → (Fin q ⊕ Fin q),
    star (wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(x, o), (T.L.strand s, false)] [a, j] Y) * readTable ι G Y (List.ofFn (Fin.cons cz z : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))) *
      wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false), (x, o)] [i, b] (List.ofFn (Fin.cons cz z : Fin ((orFine fine (x, o)).length + 1) → (Fin q ⊕ Fin q))))
  rw [outer]
  simp only [readTable_ofFn, eV, eU]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (strandColour s ⟨j, hj⟩) (fun cy _ hcy => by simp [hcy]) (by simp)]
  rw [Finset.sum_eq_single (strandColour s ⟨i, hi⟩) (fun cz _ hcz => by simp [hcz]) (by simp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [↓reduceIte, mul_one, one_mul]

/-- The coordinate matrix of the passage of the strand `A_s` through a word `Y`: at the output `y' ++ [j]` and the input
`i :: y`, the block `h^Y_(j i)(y', y)`. -/
def wordPassMatrix (T : ReplayTable K') (s : Bool) (Y : Word) (o i : List ℕ) : K' :=
  wordBlock T.q (T.pass s) Y (o.getD Y.length 0) (i.headD 0) (o.take Y.length) i.tail

/-- **The passage of a strand through a word is placed on the ranges** (Theorem 14.1): the ordered composite of the
crossings with its letters, with the blocks of the passage of the word as its coordinate matrix. -/
theorem passRange {T : ReplayTable K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
    {current : ℕ → List R.PortCurrent} {letters : List ℕ} (s : Bool) (hA : T.L.strand s ∈ letters)
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, ((tableRailCurrent R T.L current) n).length = ((tableRailFine T.L fine) n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim n)
    (iso : ∀ n ∈ letters, ∀ a b, a < T.alphabet.dim n → b < T.alphabet.dim n →
      ∑ c : Fin ((tableRailFine T.L fine) n).length → (Fin q ⊕ Fin q), star ((tableRailEmbed T.L embed) n a (List.ofFn c)) * (tableRailEmbed T.L embed) n b (List.ofFn c) =
        if a = b then 1 else 0)
    (cross : ∀ a : Letter, a.1 ∈ letters → a.1 ∈ T.oldLetters →
      RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim [(T.L.strand s, false), a] [a, (T.L.strand s, false)] (crossMatrix T s a)) :
    ∀ Y : Word, (∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters) →
      RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim ((T.L.strand s, false) :: Y) (Y ++ [(T.L.strand s, false)]) (wordPassMatrix T s Y)
  | [], _ => by
      refine (RangeMap.projector empty currentLength projection [(T.L.strand s, false)]
        (by simpa using hA)).congr_valid fun o i vo vi => ?_
      obtain ⟨j, rfl⟩ : ∃ j, o = [j] := by
        rcases vo with _ | ⟨_, _ | _⟩
        exact ⟨_, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = [k] := by
        rcases vi with _ | ⟨_, _ | _⟩
        exact ⟨_, rfl⟩
      simp [wordPassMatrix, wordBlock]
  | x :: w, hY => by
      have hx := hY x List.mem_cons_self
      have hw : ∀ a ∈ w, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters := fun a ha => hY a (List.mem_cons_of_mem x ha)
      have ih := passRange s hA empty currentLength projection iso cross w hw
      have lw : ∀ a ∈ w, a.1 ∈ letters := fun a ha => (hw a ha).1
      have lx : ∀ a ∈ [x], a.1 ∈ letters := by simpa using hx.1
      have lAx : ∀ a ∈ [(T.L.strand s, false), x], a.1 ∈ letters := by simp [hA, hx.1]
      have lxA : ∀ a ∈ [x, (T.L.strand s, false)], a.1 ∈ letters := by simp [hA, hx.1]
      have lAw : ∀ a ∈ (T.L.strand s, false) :: w, a.1 ∈ letters := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h
        exacts [hA, lw a h]
      have lwA : ∀ a ∈ w ++ [(T.L.strand s, false)], a.1 ∈ letters := fun a ha => by
        rcases List.mem_append.mp ha with h | h
        · exact lw a h
        · rw [List.mem_singleton.mp h]
          exact hA
      have M1 := RangeMap.parallel currentLength lAx lxA lw lw (cross x hx.1 hx.2)
        (RangeMap.projector empty currentLength projection w lw)
      have M2 := RangeMap.parallel currentLength lx lx lAw lwA
        (RangeMap.projector empty currentLength projection [x] lx) ih
      have S := RangeMap.series iso (V := [x, (T.L.strand s, false)] ++ w)
        (fun a ha => by
          rcases List.mem_append.mp ha with h | h
          exacts [lxA a h, lw a h]) M1 M2
      refine S.congr_valid fun o i vo vi => ?_
      rcases vo with _ | ⟨ha', vrest⟩
      rename_i a' rest
      have vrest' : Valid T.alphabet.dim (w ++ [(T.L.strand s, false)]) rest := vrest
      obtain ⟨y', jl, rfl, vy', vj⟩ : ∃ y' jl, rest = y' ++ jl ∧ Valid T.alphabet.dim w y' ∧
          Valid T.alphabet.dim [(T.L.strand s, false)] jl :=
        ⟨rest.take w.length, rest.drop w.length, (List.take_append_drop _ _).symm, vrest'.take_append,
          vrest'.drop_append⟩
      obtain ⟨j, rfl⟩ : ∃ j, jl = [j] := by
        rcases vj with _ | ⟨_, _ | _⟩
        exact ⟨_, rfl⟩
      rcases vi with _ | ⟨hi0, _ | ⟨ha, vy⟩⟩
      rename_i i0 a y
      have ly' : y'.length = w.length := vy'.length_eq.symm
      have hy : y.length = w.length := vy.length_eq.symm
      simp only [sumOver, List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero]
      have g1 : (y' ++ [j]).getD w.length 0 = j := by rw [← ly']; simp
      have t1 : (y' ++ [j]).take w.length = y' := by rw [← ly']; simp
      have inner : ∀ (m1 : Fin (T.alphabet.dim x.1)) (k : Fin (T.alphabet.dim (T.L.strand s, false).1)),
          (sumOver T.alphabet.dim w fun l =>
            (if [a'] = [m1.val] then 1 else 0) * wordPassMatrix T s w (y' ++ [j]) (k.val :: l) *
              (crossMatrix T s x [m1.val, k.val] [i0, a] * if l = y then 1 else 0)) =
          (if [a'] = [m1.val] then 1 else 0) * wordPassMatrix T s w (y' ++ [j]) (k.val :: y) *
            crossMatrix T s x [m1.val, k.val] [i0, a] := by
        intro m1 k
        rw [← MagicBlocks.sumOver_delta T.alphabet.dim w y vy (fun l => (if [a'] = [m1.val] then 1 else 0) *
          wordPassMatrix T s w (y' ++ [j]) (k.val :: l) * crossMatrix T s x [m1.val, k.val] [i0, a])]
        refine sumOver_congr _ _ fun l _ => ?_
        by_cases e : l = y
        · subst e; simp
        · simp [e, Ne.symm e]
      refine (Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun k _ => inner m1 k).trans ?_
      rw [Finset.sum_eq_single ⟨a', ha'⟩ (fun m1 _ hm => by
          refine Finset.sum_eq_zero fun k _ => ?_
          have : ¬ [a'] = [m1.val] := fun h => hm (Fin.ext (by simpa using h.symm))
          simp [this]) (by simp)]
      simp only [↓reduceIte, one_mul, wordPassMatrix, g1, t1, List.length_cons, List.getD_cons_succ,
        List.take_succ_cons, List.headD_cons, List.tail_cons, wordBlock, crossMatrix, List.getD_cons_zero]
      rw [← Fintype.sum_equiv (finCongr (T.dim_strand s)) _ _ fun k => rfl]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end SymPlGH.Record.Direct
