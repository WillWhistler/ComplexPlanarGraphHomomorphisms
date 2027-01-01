module

public import SymPlGH.Even.Direct.IslandGramRays
public import SymPlGH.Even.Direct.IslandRanges
public import SymPlGH.Even.Direct.CopyRange
public import SymPlGH.Even.Direct.FieldDecoderRange
public import SymPlGH.Even.Direct.CornerLaws
public import SymPlGH.Even.Direct.IslandRecipe
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The messages of the placed branches have finitely many rays

See Lemma 14.22: the boundary type of the six physical ends of `G_f` is fixed. Keep the parent edge
open and run a single `A_s` strand along the old contour, entering with `x` and leaving with `z`; since the
old outputs are consecutive, gluing them in reverse boundary order to the reflected disk leaves only the three
physical ends and their reflected partners. This realizes `G_f` up to a scalar and a fixed reading of the
boundary; a partial COPY product, and a subtree wrapped by any suffix of a strip, are described in the same
way, so finite type yields finitely many rays.

In the coordinates of the table with its strands, a branch on the interval `U` is a map placed on the ranges from the
parent strand letter to `U` (`ReplayTable.PlacedBranch`); its message is the Gram matrix of the array
`D((i, z, x), u) = (h^U_(z x) f_i)(u)` (`ReplayTable.branchGram`).

* The array is placed from the three ends `x`, `i`, `z` (the output of the strand bent by a cap) to `U`
  (`ReplayTable.branchArray_range`). Glued to its mirror adjoint along `U` it is placed on the six ends, a fixed pair
  of words (`ReplayTable.branchGram_range`). The mirror adjoint of a placed map is placed (`PlacedAdjoints`,
  `placedAdjoints_of_mirror`, `RangeMap.adjoint`).
* A decoder on its input word, bent along the strand by a cap (`RangeMap.bendLast`), and the unit of the strand are
  placed branches. The placed branches are closed under the COPY product, by the duplication of the strand, and under
  the wrap by a strip, the passage of the strand through the word with its input bent (`ReplayTable.placedBranch_ofState`,
  `ReplayTable.placedBranch_unit`, `ReplayTable.placedBranch_copy`, `ReplayTable.placedBranch_strip`).
* The matrices placed between two fixed words lie on finitely many rays by FRT (`RangeMap.rays_finite`).

So the messages of the placed branches, with zero, are a family for the ray table (`ReplayTable.rayFamily_placed`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'}

local notation "Colour" => Fin q ⊕ Fin q

/-- The entry of a list with one more entry at its length. -/
theorem getD_append_singleton_length (l : List ℕ) (a d : ℕ) : (l ++ [a]).getD l.length d = a := by
  simp

/-! ## Adjoints and bends -/

section Adjoints

variable (R ι) in
/-- **The placed maps are closed under the mirror adjoint** (Lemma 14.22): the
conjugate transpose of a placed map is placed between the exchanged words. -/
def PlacedAdjoints : Prop :=
  ∀ {u v : List Bool} {pu pv : List R.PortCurrent} {F : List Colour → List Colour → K'},
    PlacedMap R ι u v pu pv F → PlacedMap R ι v u pv pu (fun Y Z => star (F Z Y))

/-- **A mirror placement with conjugate labels gives the placed adjoints** (Section 13): the placed adjoint of an
operator has the conjugate transpose of its table as its table. -/
theorem placedAdjoints_of_mirror {φ : K' →+* ℂ} (inj : Function.Injective φ)
    (starMap : ∀ z, φ (star z) = star (φ z)) {embedC : P.field.K →+* ℂ} (hι : ∀ z, φ (ι z) = embedC z)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, embedC (P.block x y ^ (M.period - 1)) = star (embedC (P.block x y)))
    (left : ∀ m x, embedC (P.leftFields.get (M.leftLabel m) x) = star (embedC (P.leftFields.get m x)))
    (right : ∀ m y, embedC (P.rightFields.get (M.rightLabel m) y) = star (embedC (P.rightFields.get m y))) :
    PlacedAdjoints R ι := by
  intro u v pu pv F h
  obtain ⟨G, c, hc, hG⟩ := h
  refine ⟨G.adjoint M, star c, star_ne_zero.mpr hc, fun y z => inj ?_⟩
  have e := congrFun (congrFun (G.table_map_adjoint M embedC edge left right) y) z
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply] at e
  show φ (ι ((G.adjoint M).table y z)) = φ (star c * star (F (List.ofFn z) (List.ofFn y)))
  rw [hι, e, ← hι, hG z y, ← starMap, star_mul']

variable {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'} {current : ℕ → List R.PortCurrent}
  {dim : ℕ → ℕ}

/-- **The mirror adjoint of a map placed on the ranges is placed on the ranges**, with the conjugate transpose of its
coordinate matrix. -/
theorem RangeMap.adjoint (adj : PlacedAdjoints R ι) {U V : Word} {M : List ℕ → List ℕ → K'}
    (h : RangeMap R ι fine embed current dim U V M) :
    RangeMap R ι fine embed current dim V U (fun o i => star (M i o)) := by
  unfold RangeMap at h ⊢
  refine (adj h).congr fun Y Z _ _ => ?_
  unfold rangeKernel
  simp only [star_sumOver]
  rw [sumOver_comm]
  refine sumOver_congr _ _ fun i _ => sumOver_congr _ _ fun o _ => ?_
  rw [star_mul', star_mul', star_star]
  ring

/-- **The last output of a map placed on the ranges bends to an input** (Theorem 14.1): a map `V → W x` gives a map
`V xᵛ → W` by a cap on the right, the bent output read at the last input. -/
theorem RangeMap.bendLast {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n →
      ∑ c : Fin (fine n).length → Colour, star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0)
    {V W : Word} {x : Letter} (hV : ∀ a ∈ V, a.1 ∈ letters) (hW : ∀ a ∈ W, a.1 ∈ letters) (hx : x.1 ∈ letters)
    {S : List ℕ → List ℕ → K'} (h : RangeMap R ι fine embed current dim V (W ++ [x]) S) :
    RangeMap R ι fine embed current dim (V ++ [(x.1, !x.2)]) W
      (fun o i => S (o ++ i.drop V.length) (i.take V.length)) := by
  set xd : Letter := (x.1, !x.2) with hxd
  have lx : ∀ a ∈ [x], a.1 ∈ letters := fun a ha => by rw [List.mem_singleton.mp ha]; exact hx
  have lxd : ∀ a ∈ [xd], a.1 ∈ letters := fun a ha => by rw [List.mem_singleton.mp ha]; exact hx
  have lWx : ∀ a ∈ W ++ [x], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h' | h'
    exacts [hW a h', lx a h']
  have lxxd : ∀ a ∈ [x] ++ [xd], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h' | h'
    exacts [lx a h', lxd a h']
  have lmid : ∀ a ∈ W ++ ([x] ++ [xd]), a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h' | h'
    exacts [hW a h', lxxd a h']
  have Par := RangeMap.parallel currentLength hV lWx lxd lxd h
    (RangeMap.projector empty currentLength projection [xd] lxd)
  rw [List.append_assoc] at Par
  have Cap := RangeMap.cap empty currentLength projection [xd] lxd
  have dxd : WordNode.dualWord [xd] = [x] := by
    rw [hxd, dualWord_singleton_letter, Bool.not_not]
  rw [dxd] at Cap
  have Par2 := RangeMap.parallel currentLength hW hW lxxd (fun a ha => by simp at ha)
    (RangeMap.projector empty currentLength projection W hW) Cap
  rw [List.append_nil] at Par2
  refine (RangeMap.series iso lmid Par Par2).congr_valid fun o i vo vi => ?_
  obtain ⟨i₁, d, rfl, vi₁, vd⟩ : ∃ i₁ d, i = i₁ ++ d ∧ Valid dim V i₁ ∧ Valid dim [xd] d :=
    ⟨i.take V.length, i.drop V.length, (List.take_append_drop _ _).symm, vi.take_append, vi.drop_append⟩
  obtain ⟨i₀, hi₀, rfl⟩ := singleton_valid_iff.mp vd
  have li₁ : i₁.length = V.length := vi₁.length_eq.symm
  have lo : o.length = W.length := vo.length_eq.symm
  have hWx : (W ++ [x]).length = W.length + 1 := by simp
  have h1 : o.take W.length = o := List.take_of_length_le (le_of_eq lo)
  have h2 : o.drop W.length = [] := List.drop_of_length_le (le_of_eq lo)
  simp only [List.take_left' li₁, List.drop_left' li₁, hWx, h1, h2]
  rw [sumOver_append_word]
  refine (sumOver_congr _ W fun w vw => ?_).trans (MagicBlocks.sumOver_delta dim W o vo (fun w => S (w ++ [i₀]) i₁))
  have lw : w.length = W.length := vw.length_eq.symm
  rw [sumOver_append_word]
  calc _ = sumOver dim [x] (fun a => sumOver dim [xd] (fun b =>
          ((if o = w then (1 : K') else 0) * (if b = a then 1 else 0) * S (w ++ a) i₁) *
            (if b = [i₀] then 1 else 0))) := by
        refine sumOver_congr _ _ fun a va => sumOver_congr _ _ fun b vb => ?_
        obtain ⟨a₀, -, rfl⟩ := singleton_valid_iff.mp va
        obtain ⟨b₀, -, rfl⟩ := singleton_valid_iff.mp vb
        have h3 : (w ++ ([a₀] ++ [b₀])).take W.length = w := List.take_left' lw
        have h4 : (w ++ ([a₀] ++ [b₀])).drop W.length = [a₀] ++ [b₀] := List.drop_left' lw
        have h5 : (w ++ ([a₀] ++ [b₀])).take (W.length + 1) = w ++ [a₀] := by
          rw [← List.append_assoc]
          exact List.take_left' (by simp [lw])
        have h6 : (w ++ ([a₀] ++ [b₀])).drop (W.length + 1) = [b₀] := by
          rw [← List.append_assoc]
          exact List.drop_left' (by simp [lw])
        simp only [h3, h4, h5, h6]
        show ((if o = w then (1 : K') else 0) * (if True ∧ [b₀] = [a₀].reverse then 1 else 0)) *
            (S (w ++ [a₀]) i₁ * (if [b₀] = [i₀] then 1 else 0)) = _
        simp only [List.reverse_singleton, true_and]
        ring
    _ = sumOver dim [x] (fun a => (if o = w then (1 : K') else 0) * (if [i₀] = a then 1 else 0) * S (w ++ a) i₁) :=
        sumOver_congr _ _ fun a _ => sumOver_delta_right dim [xd] [i₀] (valid_singleton_lt hi₀)
          (fun b => (if o = w then (1 : K') else 0) * (if b = a then 1 else 0) * S (w ++ a) i₁)
    _ = (if o = w then (1 : K') else 0) * S (w ++ [i₀]) i₁ := by
        refine Eq.trans ?_ (MagicBlocks.sumOver_delta dim [x] [i₀] (valid_singleton_lt hi₀)
          (fun a => (if o = w then (1 : K') else 0) * S (w ++ a) i₁))
        exact sumOver_congr _ _ fun a _ => by ring

/-- **The matrices placed between two fixed words lie on finitely many rays** (Lemma 14.22): read at fixed coordinates,
a matrix placed on the ranges is a nonzero multiple of a fixed reading of the table of a placed operator between the two
physical words, so its ray is a function of the ray of the operator. -/
theorem RangeMap.rays_finite [DecidableEq K'] {letters : List ℕ}
    (iso : ∀ n ∈ letters, ∀ a b, a < dim n → b < dim n →
      ∑ c : Fin (fine n).length → Colour, star (embed n a (List.ofFn c)) * embed n b (List.ofFn c) =
        if a = b then 1 else 0)
    {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ letters) (hV : ∀ a ∈ V, a.1 ∈ letters)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (wordFine fine U).get (wordFine fine V).get)).Finite)
    {κ : Type} [Fintype κ] (ro ri : κ → κ → List ℕ) (vo : ∀ k k', Valid dim V (ro k k'))
    (vi : ∀ k k', Valid dim U (ri k k')) :
    {ρ | ∃ M, RangeMap R ι fine embed current dim U V M ∧ rayOf (fun k k' => M (ro k k') (ri k k')) = ρ}.Finite := by
  classical
  let Ψ : Matrix (Fin (wordFine fine V).length → Colour) (Fin (wordFine fine U).length → Colour) P.field.K →
      Matrix κ κ K' := fun t k k' => compress ι fine embed U V t (ro k k') (ri k k')
  have Ψsmul : ∀ (u : P.field.K) t, Ψ (u • t) = ι u • Ψ t := by
    intro u t
    funext k k'
    show compress ι fine embed U V (u • t) (ro k k') (ri k k') =
      ι u * compress ι fine embed U V t (ro k k') (ri k k')
    simp only [compress, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  let choose : Submodule P.field.K ((Fin ((wordFine fine U).length + (wordFine fine V).length) → Colour) →
      P.field.K) → Option (Matrix κ κ K') := fun r =>
    if h : ∃ G : MarkedRectangularOperator R (wordFine fine U).get (wordFine fine V).get
        (currentAt R (wordCurrent R current U)) (currentAt R (wordCurrent R current V)),
        projectiveRay P.field.K G.gadget.tensor = r then rayOf (Ψ (Classical.choose h).table) else none
  apply ((finite.image choose).insert none).subset
  rintro _ ⟨M, ⟨G, c, hc, hG⟩, rfl⟩
  have hM : (fun k k' => M (ro k k') (ri k k')) = c⁻¹ • Ψ G.table := by
    funext k k'
    rw [Matrix.smul_apply, smul_eq_mul]
    show M (ro k k') (ri k k') = c⁻¹ * compress ι fine embed U V G.table (ro k k') (ri k k')
    unfold compress
    simp only [hG]
    rw [← compress_rangeKernel iso hU hV M (ro k k') (ri k k') (vo k k') (vi k k'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  rw [hM, rayOf_smul (inv_ne_zero hc)]
  by_cases zero : G.gadget.tensor = 0
  · left
    have ht : G.table = 0 := by
      funext y x
      simp only [MarkedRectangularOperator.table, Matrix.of_apply, zero, Pi.zero_apply, Matrix.zero_apply]
    have hΨ : Ψ G.table = 0 := by
      rw [ht, show (0 : Matrix (Fin (wordFine fine V).length → Colour) (Fin (wordFine fine U).length → Colour)
        P.field.K) = (0 : P.field.K) • 0 from (zero_smul _ _).symm, Ψsmul, map_zero, zero_smul]
    rw [hΨ, rayOf_zero]
  · right
    refine ⟨projectiveRay P.field.K G.gadget.tensor, ⟨G.gadget, zero, rfl⟩, ?_⟩
    have h : ∃ G' : MarkedRectangularOperator R (wordFine fine U).get (wordFine fine V).get
        (currentAt R (wordCurrent R current U)) (currentAt R (wordCurrent R current V)),
        projectiveRay P.field.K G'.gadget.tensor = projectiveRay P.field.K G.gadget.tensor := ⟨G, rfl⟩
    simp only [choose, h, ↓reduceDIte]
    obtain ⟨u, hu⟩ := (projectiveRay_eq_iff P.field.K _ _).mp (Classical.choose_spec h)
    have ht : G.table = (u : P.field.K) • (Classical.choose h).table := by
      funext y x
      have e := congrFun hu (operatorContour x y)
      rw [Pi.smul_apply, Units.smul_def, smul_eq_mul] at e
      show G.gadget.tensor (operatorContour x y) = (u : P.field.K) * (Classical.choose h).gadget.tensor (operatorContour x y)
      exact e.symm
    rw [ht, Ψsmul, rayOf_smul ((map_ne_zero ι).mpr u.ne_zero)]

end Adjoints


/-! ## The placed branches -/

section Branches

variable {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'} {current : ℕ → List R.PortCurrent}
  {letters : List ℕ}

variable (R ι fine embed current) in
/-- A map placed on the ranges in the coordinates of the table with its strands. -/
abbrev ReplayTable.RailMap (T : ReplayTable K') (U V : Word) (M : List ℕ → List ℕ → K') : Prop :=
  RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
    U V M

variable (R ι fine embed current) in
/-- **A placed branch on the interval `U`** (Lemma 14.22: a subtree read from its parent, its old
contour ports in order): `U` is a word of old letters and `F` is placed on the ranges from the parent strand letter to
`U`. -/
def ReplayTable.PlacedBranch (T : ReplayTable K') (s : Bool) (U : Word) (F : List ℕ → List ℕ → K') : Prop :=
  (∀ a ∈ U, a.1 ∈ T.oldLetters) ∧ T.RailMap R ι fine embed current [(T.L.strand s, true)] U F

/-- **The message of a branch** (Lemma 14.22: `G_f = D_f D_f^*` with
`D_f((i, z, x), u) = (h^U_(z x) f_i)(u)`), the state
`f_i` read at the parent colour `i`. -/
def ReplayTable.branchGram (T : ReplayTable K') (s : Bool) (U : Word) (F : List ℕ → List ℕ → K') :
    GramMsg T.q K' :=
  gramOn T.old.dim U (T.gramArray s U (fun u i => F u [i]))

variable (R ι fine embed current) in
/-- **The messages of the placed branches**, with zero. -/
def ReplayTable.placedGrams (T : ReplayTable K') (s : Bool) : Set (GramMsg T.q K') :=
  {G | G = 0 ∨ ∃ U F, T.PlacedBranch R ι fine embed current s U F ∧ T.branchGram s U F = G}

/-- **A state of `U [A_s]` bends to a placed branch on `U`** (Theorem 14.1): its strand letter
becomes the parent edge. -/
theorem ReplayTable.placedBranch_ofState {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) {s : Bool} {U : Word} (hU : ∀ a ∈ U, a.1 ∈ T.oldLetters)
    {S : List ℕ → List ℕ → K'} (h : T.RailMap R ι fine embed current [] (U ++ [(T.L.strand s, false)]) S) :
    T.PlacedBranch R ι fine embed current s U (fun o i => S (o ++ i) []) :=
  ⟨hU, RangeMap.bendLast hc.empty hc.currentLength hc.projection hc.iso (V := []) (x := (T.L.strand s, false))
    (fun a ha => by simp at ha) (fun a ha => hold _ (hU a ha)) (hc.strand s) h⟩

/-- The message of a decoder bent to a branch is the message of the decoder. -/
theorem ReplayTable.branchGram_decoder (T : ReplayTable K') {s : Bool} {dec : ℕ} (hdec : dec ∈ T.decoders s)
    (Z : Word) :
    T.branchGram s Z (fun o i => T.alphabet.coupon dec [] (Z ++ [(T.L.strand s, false)]) (o ++ i) []) =
      T.decoderGram s dec Z := by
  unfold ReplayTable.branchGram ReplayTable.decoderGram
  rw [T.alphabet_coupon_decoder hdec]

/-- **The unit of the strand is a placed branch on the empty interval** (Lemma 14.22). -/
theorem ReplayTable.placedBranch_unit {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) (hq : T.q = q) (s : Bool)
    (unit : ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c : P.field.K),
      c ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c else 0) :
    T.PlacedBranch R ι fine embed current s [] (fun _ _ => 1) :=
  T.placedBranch_ofState (U := []) (S := fun _ _ => 1) hc hold (fun _ ha => absurd ha List.not_mem_nil)
    (unitRange hc.strandsApart hq s unit)

/-- **The placed branches are closed under the COPY product** (Lemma 14.22): the duplication of the strand at the parent
edge. -/
theorem ReplayTable.placedBranch_copy {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) (hq : T.q = q) {s : Bool}
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0))
      (c : P.field.K), c ≠ 0 ∧ ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c else 0)
    {U V : Word} {F₁ F₂ : List ℕ → List ℕ → K'} (h₁ : T.PlacedBranch R ι fine embed current s U F₁)
    (h₂ : T.PlacedBranch R ι fine embed current s V F₂) :
    T.PlacedBranch R ι fine embed current s (U ++ V)
      (fun o i => F₁ (o.take U.length) i * F₂ (o.drop U.length) i) := by
  obtain ⟨oU, hF₁⟩ := h₁
  obtain ⟨oV, hF₂⟩ := h₂
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with h | h
    exacts [oU a h, oV a h]
  have hA := hc.strand s
  have lA : ∀ a ∈ [(T.L.strand s, true)], a.1 ∈ letters := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hA
  have lAA : ∀ a ∈ [(T.L.strand s, true), (T.L.strand s, true)], a.1 ∈ letters := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hA
    · rw [List.mem_singleton.mp ha]; exact hA
  have flip := strand_samePhysical (fine := fine) (embed := embed) (current := current) hc.strandsApart s
  have flip' : SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      (T.L.strand s, false) (T.L.strand s, true) :=
    ⟨flip.1.symm, flip.2.1.symm, flip.2.2.1.symm, fun j c => (flip.2.2.2 j c).symm⟩
  have D := RangeMap.congr_same (List.Forall₂.cons flip' List.Forall₂.nil)
    (List.Forall₂.cons flip' (List.Forall₂.cons flip' List.Forall₂.nil))
    (dupRange (ι := ι) hc.strandsApart hq s dup)
  have Par := RangeMap.parallel hc.currentLength lA (fun a ha => hold _ (oU a ha)) lA
    (fun a ha => hold _ (oV a ha)) hF₁ hF₂
  refine (RangeMap.series hc.iso lAA D Par).congr_valid fun o i _ vi => ?_
  obtain ⟨i₀, hi₀, rfl⟩ := singleton_valid_iff.mp vi
  rw [sumOver_delta_right _ _ ([i₀] ++ [i₀]) (List.Forall₂.cons hi₀ (List.Forall₂.cons hi₀ List.Forall₂.nil))]
  rfl

/-- **The strip of the strand on a word, bent to a branch** (Lemma 14.22): the passage of the strand through `Y`, its
input word bent to the right and its output strand bent to the parent edge, placed from the parent strand letter to
`Y [A_s] Yᵛ`. -/
theorem ReplayTable.stripBend_range {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) (s : Bool) {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) :
    T.RailMap R ι fine embed current [(T.L.strand s, true)] (Y ++ ([(T.L.strand s, true)] ++ WordNode.dualWord Y))
      (fun o i => wordPassMatrix T s Y ((o ++ i).take (Y.length + 1)) ((o ++ i).drop (Y.length + 1)).reverse) := by
  have hA := hc.strand s
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => hold _ (hY a ha)
  have lYd : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ lY b hb
  have Pass := passRange s hA hc.empty hc.currentLength hc.projection hc.iso (hc.cross s) Y
    (fun a ha => ⟨lY a ha, hY a ha⟩)
  have hU : ∀ a ∈ (T.L.strand s, false) :: Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | h
    exacts [hA, lY a h]
  have hV : ∀ a ∈ Y ++ [(T.L.strand s, false)], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact lY a h
    · rw [List.mem_singleton.mp h]; exact hA
  have B := RangeMap.bendInput hc.currentLength hU hV Pass
  rw [dualWord_cons] at B
  simp only [Bool.not_false] at B
  rw [show Y ++ [(T.L.strand s, false)] ++ (WordNode.dualWord Y ++ [(T.L.strand s, true)]) =
    (Y ++ [(T.L.strand s, false)] ++ WordNode.dualWord Y) ++ [(T.L.strand s, true)] by simp] at B
  have lW : ∀ a ∈ Y ++ [(T.L.strand s, false)] ++ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [hV a h, lYd a h]
  have Bd := RangeMap.bendLast hc.empty hc.currentLength hc.projection hc.iso (V := [])
    (x := (T.L.strand s, true)) (fun a ha => by simp at ha) lW hA B
  rw [List.append_assoc] at Bd
  have flip := strand_samePhysical (fine := fine) (embed := embed) (current := current) hc.strandsApart s
  have flip' : SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      (T.L.strand s, false) (T.L.strand s, true) :=
    ⟨flip.1.symm, flip.2.1.symm, flip.2.2.1.symm, fun j c => (flip.2.2.2 j c).symm⟩
  have refl : ∀ W : Word, List.Forall₂ (SamePhysical R (tableRailFine T.L fine) (tableRailEmbed T.L embed)
      (tableRailCurrent R T.L current)) W W := fun W => List.forall₂_same.mpr fun a _ => SamePhysical.refl a
  refine (RangeMap.congr_same (List.Forall₂.cons flip' List.Forall₂.nil)
    (List.rel_append (refl Y) (List.Forall₂.cons flip' (refl _))) Bd).congr_valid fun o i _ _ => ?_
  simp only [List.length_append, List.length_singleton, List.length_nil, List.drop_zero]

/-- **The placed branches are closed under the wrap by a strip** (Lemma 14.22): the strip of the strand on the word,
bent to a branch, followed by the branch inside. -/
theorem ReplayTable.placedBranch_strip {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) {s : Bool} {Y U : Word} (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters)
    {F : List ℕ → List ℕ → K'} (hF : T.PlacedBranch R ι fine embed current s U F) :
    T.PlacedBranch R ι fine embed current s (Y ++ (U ++ WordNode.dualWord Y))
      (fun o i => T.stripLeg s Y (fun u j => F u [j]) o (i.headD 0)) := by
  obtain ⟨oU, hFr⟩ := hF
  have oYd : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ T.oldLetters := fun a ha => by
    obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    exact e ▸ hY b hb
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with h | h
    · exact hY a h
    · rcases List.mem_append.mp h with h' | h'
      exacts [oU a h', oYd a h']
  have hA := hc.strand s
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => hold _ (hY a ha)
  have lU : ∀ a ∈ U, a.1 ∈ letters := fun a ha => hold _ (oU a ha)
  have lYd : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => hold _ (oYd a ha)
  have lA : ∀ a ∈ [(T.L.strand s, true)], a.1 ∈ letters := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hA
  have lAYd : ∀ a ∈ [(T.L.strand s, true)] ++ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lA a h, lYd a h]
  have lUYd : ∀ a ∈ U ++ WordNode.dualWord Y, a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lU a h, lYd a h]
  have lmid : ∀ a ∈ Y ++ ([(T.L.strand s, true)] ++ WordNode.dualWord Y), a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lY a h, lAYd a h]
  have Inner := RangeMap.parallel hc.currentLength lA lU lYd lYd hFr
    (RangeMap.projector hc.empty hc.currentLength hc.projection _ lYd)
  have Par3 := RangeMap.parallel hc.currentLength lY lY lAYd lUYd
    (RangeMap.projector hc.empty hc.currentLength hc.projection _ lY) Inner
  refine (RangeMap.series hc.iso lmid (T.stripBend_range hc hold s hY) Par3).congr_valid fun o i vo vi => ?_
  obtain ⟨x₀, -, rfl⟩ := singleton_valid_iff.mp vi
  obtain ⟨p, r, rfl, vp, vr⟩ : ∃ p r, o = p ++ r ∧ Valid T.alphabet.dim Y p ∧
      Valid T.alphabet.dim (U ++ WordNode.dualWord Y) r :=
    ⟨o.take Y.length, o.drop Y.length, (List.take_append_drop _ _).symm, vo.take_append, vo.drop_append⟩
  obtain ⟨u, c, rfl, vu, vc⟩ : ∃ u c, r = u ++ c ∧ Valid T.alphabet.dim U u ∧
      Valid T.alphabet.dim (WordNode.dualWord Y) c :=
    ⟨r.take U.length, r.drop U.length, (List.take_append_drop _ _).symm, vr.take_append, vr.drop_append⟩
  have lp : p.length = Y.length := vp.length_eq.symm
  have lu : u.length = U.length := vu.length_eq.symm
  have lc : c.length = Y.length := vc.length_eq.symm.trans (length_dualWord Y)
  have hR : T.stripLeg s Y (fun u j => F u [j]) (p ++ (u ++ c)) ([x₀].headD 0) =
      ∑ v : Fin T.q, wordBlock T.q (T.pass s) Y v.val x₀ p c.reverse * F u [v.val] := by
    obtain ⟨e₁, e₂, e₃⟩ := strip_parts p u c lp lc
    simp only [ReplayTable.stripLeg, e₁, e₂, e₃, List.headD_cons]
  rw [hR]
  simp only [List.take_left' lp, List.drop_left' lp, List.take_left' lu, List.drop_left' lu]
  rw [sumOver_append_word]
  calc _ = sumOver T.alphabet.dim Y (fun p' => (if p = p' then (1 : K') else 0) *
          ∑ v : Fin T.q, wordBlock T.q (T.pass s) Y v.val x₀ p' c.reverse * F u [v.val]) := by
        refine sumOver_congr _ _ fun p' vp' => ?_
        have lp' : p'.length = Y.length := vp'.length_eq.symm
        rw [sumOver_append_word]
        calc _ = sumOver T.alphabet.dim [(T.L.strand s, true)] (fun v => (if p = p' then (1 : K') else 0) *
                (F u v * wordBlock T.q (T.pass s) Y (v.headD 0) x₀ p' c.reverse)) := by
              refine sumOver_congr _ _ fun v vv => ?_
              obtain ⟨v₀, -, rfl⟩ := singleton_valid_iff.mp vv
              refine (sumOver_congr _ _ fun c' vc' => ?_).trans (MagicBlocks.sumOver_delta _ _ c vc
                (fun c' => (if p = p' then (1 : K') else 0) *
                  (F u [v₀] * wordBlock T.q (T.pass s) Y v₀ x₀ p' c'.reverse)))
              have h1 : (p' ++ ([v₀] ++ c')).take Y.length = p' := List.take_left' lp'
              have h2 : (p' ++ ([v₀] ++ c')).drop Y.length = [v₀] ++ c' := List.drop_left' lp'
              have hsplit : p' ++ ([v₀] ++ c') ++ [x₀] = (p' ++ [v₀]) ++ (c' ++ [x₀]) := by simp
              have h3 : (p' ++ ([v₀] ++ c') ++ [x₀]).take (Y.length + 1) = p' ++ [v₀] := by
                rw [hsplit]
                exact List.take_left' (by simp [lp'])
              have h4 : (p' ++ ([v₀] ++ c') ++ [x₀]).drop (Y.length + 1) = c' ++ [x₀] := by
                rw [hsplit]
                exact List.drop_left' (by simp [lp'])
              have h5 : wordPassMatrix T s Y (p' ++ [v₀]) (c' ++ [x₀]).reverse =
                  wordBlock T.q (T.pass s) Y v₀ x₀ p' c'.reverse := by
                unfold wordPassMatrix
                rw [List.reverse_append, ← lp', List.take_left, getD_append_singleton_length]
                rfl
              simp only [h1, h2, h3, h4, h5]
              show ((if p = p' then (1 : K') else 0) * (F u [v₀] * (if c = c' then 1 else 0))) *
                  wordBlock T.q (T.pass s) Y v₀ x₀ p' c'.reverse =
                (if c = c' then 1 else 0) * ((if p = p' then (1 : K') else 0) *
                  (F u [v₀] * wordBlock T.q (T.pass s) Y v₀ x₀ p' c'.reverse))
              ring
          _ = (if p = p' then (1 : K') else 0) *
              ∑ v : Fin T.q, wordBlock T.q (T.pass s) Y v.val x₀ p' c.reverse * F u [v.val] := by
              rw [sumOver_mul_left]
              congr 1
              show ∑ k : Fin (T.alphabet.dim (T.L.strand s, true).1),
                  F u [k.val] * wordBlock T.q (T.pass s) Y k.val x₀ p' c.reverse = _
              refine (Fintype.sum_equiv (finCongr (T.dim_strand s)) _
                (fun v : Fin T.q => F u [v.val] * wordBlock T.q (T.pass s) Y v.val x₀ p' c.reverse)
                (fun _ => rfl)).trans ?_
              exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ = _ := MagicBlocks.sumOver_delta _ _ p vp _

/-- The message of a branch wrapped by a strip is its message wrapped by the strip. -/
theorem ReplayTable.branchGram_strip (T : ReplayTable K') (s : Bool) (Y U : Word) (F : List ℕ → List ℕ → K') :
    T.branchGram s (Y ++ (U ++ WordNode.dualWord Y))
        (fun o i => T.stripLeg s Y (fun u j => F u [j]) o (i.headD 0)) =
      T.stripGram s Y (T.branchGram s U F) :=
  T.gramOn_strip (fun u j => F u [j])

/-- The empty strip of zero. -/
theorem ReplayTable.stripGram_zero (T : ReplayTable K') (s : Bool) (Y : Word) : T.stripGram s Y 0 = 0 := by
  simpa using T.stripGram_smul s Y 0 0

/-- **The word of the three ends of a message** (Lemma 14.22): the input of the strand, the
parent edge and the output of the strand bent. -/
def ReplayTable.endWord (T : ReplayTable K') (s : Bool) : Word :=
  [(T.L.strand s, false), (T.L.strand s, true), (T.L.strand s, true)]

/-- The reading of the coordinates `(i, z, x)` of a message on the three ends: `x`, `i`, `z`. -/
def endRead {n : ℕ} (r : Fin n × Fin n × Fin n) : List ℕ := [r.2.2.val, r.1.val, r.2.1.val]

/-- The end read is a valid assignment of the end word. -/
theorem ReplayTable.valid_endRead (T : ReplayTable K') (s : Bool) (r : Fin T.q × Fin T.q × Fin T.q) :
    Valid T.alphabet.dim (T.endWord s) (endRead r) := by
  have h : ∀ k : Fin T.q, k.val < T.alphabet.dim (T.L.strand s) := fun k => (T.dim_strand s).symm ▸ k.isLt
  exact List.Forall₂.cons (h _) (List.Forall₂.cons (h _) (List.Forall₂.cons (h _) List.Forall₂.nil))

/-- **The array of a placed branch is placed on the ranges** (Lemma 14.22): from the three ends to the interval, the
output of the strand bent by a cap, with the entries `D((i, z, x), u)` at the reading of the ends. -/
theorem ReplayTable.branchArray_range {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) {s : Bool} {U : Word} {F : List ℕ → List ℕ → K'}
    (hF : T.PlacedBranch R ι fine embed current s U F) :
    ∃ D : List ℕ → List ℕ → K', T.RailMap R ι fine embed current (T.endWord s) U D ∧
      ∀ u, Valid T.alphabet.dim U u → ∀ r : Fin T.q × Fin T.q × Fin T.q,
        D u (endRead r) = T.gramArray s U (fun u' i => F u' [i]) r u := by
  obtain ⟨oU, hFr⟩ := hF
  have hA := hc.strand s
  have lU : ∀ a ∈ U, a.1 ∈ letters := fun a ha => hold _ (oU a ha)
  have lAf : ∀ a ∈ [(T.L.strand s, false)], a.1 ∈ letters := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hA
  have lAt : ∀ a ∈ [(T.L.strand s, true)], a.1 ∈ letters := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hA
  have lAU : ∀ a ∈ [(T.L.strand s, false)] ++ U, a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lAf a h, lU a h]
  have lAA : ∀ a ∈ [(T.L.strand s, false)] ++ [(T.L.strand s, true)], a.1 ∈ letters := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    exacts [lAf a h, lAt a h]
  have Par := RangeMap.parallel hc.currentLength lAf lAf lAt lU
    (RangeMap.projector hc.empty hc.currentLength hc.projection _ lAf) hFr
  have Pass := passRange s hA hc.empty hc.currentLength hc.projection hc.iso (hc.cross s) U
    (fun a ha => ⟨lU a ha, oU a ha⟩)
  have Dm := RangeMap.series hc.iso lAU Par Pass
  have D' := RangeMap.bendLast hc.empty hc.currentLength hc.projection hc.iso (x := (T.L.strand s, false)) lAA lU hA
    Dm
  refine ⟨_, D', fun u vu r => ?_⟩
  have hx : r.2.2.val < T.alphabet.dim (T.L.strand s) := (T.dim_strand s).symm ▸ r.2.2.isLt
  have lu : u.length = U.length := vu.length_eq.symm
  show sumOver T.alphabet.dim ([(T.L.strand s, false)] ++ U) (fun m => wordPassMatrix T s U (u ++ [r.2.1.val]) m *
      ((if m.take 1 = [r.2.2.val] then (1 : K') else 0) * F (m.drop 1) [r.1.val])) =
    T.gramArray s U (fun u' i => F u' [i]) r u
  rw [sumOver_append_word]
  calc _ = sumOver T.alphabet.dim [(T.L.strand s, false)] (fun a => (if [r.2.2.val] = a then (1 : K') else 0) *
          sumOver T.alphabet.dim U (fun u' => wordPassMatrix T s U (u ++ [r.2.1.val]) (a ++ u') * F u' [r.1.val])) := by
        refine sumOver_congr _ _ fun a va => ?_
        obtain ⟨a₀, -, rfl⟩ := singleton_valid_iff.mp va
        rw [← sumOver_mul_left]
        refine sumOver_congr _ _ fun u' _ => ?_
        show wordPassMatrix T s U (u ++ [r.2.1.val]) ([a₀] ++ u') *
            ((if [a₀] = [r.2.2.val] then (1 : K') else 0) * F u' [r.1.val]) =
          (if [r.2.2.val] = [a₀] then (1 : K') else 0) *
            (wordPassMatrix T s U (u ++ [r.2.1.val]) ([a₀] ++ u') * F u' [r.1.val])
        by_cases e : a₀ = r.2.2.val
        · subst e
          simp
        · have e' : ¬ [a₀] = [r.2.2.val] := fun h => e (by simpa using h)
          have e'' : ¬ [r.2.2.val] = [a₀] := fun h => e (by simpa using h.symm)
          simp [e', e'']
    _ = sumOver T.alphabet.dim U
          (fun u' => wordPassMatrix T s U (u ++ [r.2.1.val]) ([r.2.2.val] ++ u') * F u' [r.1.val]) :=
        MagicBlocks.sumOver_delta _ _ _ (valid_singleton_lt hx) _
    _ = _ := by
        rw [T.sumOver_old_dim U oU]
        unfold ReplayTable.gramArray
        refine sumOver_congr _ _ fun u' _ => ?_
        unfold wordPassMatrix
        rw [← lu, List.take_left, getD_append_singleton_length]
        rfl

/-- **The message of a placed branch is placed on the six ends** (Lemma 14.22: glued to the reflected disk in
reverse boundary order, the old outputs leave just the three physical ends and their reflected partners, which
realizes `G_f` up to a fixed reading of the boundary and a scalar): the array glued to its mirror adjoint along the
interval. -/
theorem ReplayTable.branchGram_range {T : ReplayTable K'} (hc : RailCoords R ι T fine embed current letters)
    (hold : ∀ x ∈ T.oldLetters, x ∈ letters) (adj : PlacedAdjoints R ι) {s : Bool} {U : Word}
    {F : List ℕ → List ℕ → K'} (hF : T.PlacedBranch R ι fine embed current s U F) :
    ∃ M : List ℕ → List ℕ → K', T.RailMap R ι fine embed current (T.endWord s) (T.endWord s) M ∧
      T.branchGram s U F = fun r r' => M (endRead r') (endRead r) := by
  obtain ⟨D, hD, hDe⟩ := T.branchArray_range hc hold hF
  have oU := hF.1
  refine ⟨_, RangeMap.series hc.iso (fun a ha => hold _ (oU a ha)) hD (RangeMap.adjoint adj hD), ?_⟩
  funext r r'
  unfold ReplayTable.branchGram gramOn
  rw [← T.sumOver_old_dim U oU]
  refine sumOver_congr _ _ fun u vu => ?_
  rw [hDe u vu r, hDe u vu r']
  ring

/-- **The messages of the placed branches are a family for the ray table** (Lemma 14.22): the
decoders of the shore on old words are placed or vanish, the unit is the empty product, the family is closed under the
COPY product and the wraps by the old letters, and its rays are finite by FRT at the six ends. -/
theorem ReplayTable.rayFamily_placed [DecidableEq K'] {T : ReplayTable K'}
    (hc : RailCoords R ι T fine embed current letters) (hold : ∀ x ∈ T.oldLetters, x ∈ letters) (hq : T.q = q)
    (s : Bool)
    (unit : ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c : P.field.K),
      c ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c else 0)
    (dup : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0))
      (c : P.field.K), c ≠ 0 ∧ ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c else 0)
    (adj : PlacedAdjoints R ι) (finite : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite)
    (hdec : ∀ dec ∈ T.decoders s, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ T.oldLetters) →
      T.RailMap R ι fine embed current [] (Z ++ [(T.L.strand s, false)])
          (T.alphabet.coupon dec [] (Z ++ [(T.L.strand s, false)])) ∨
        ∀ o, T.old.coupon dec [] (Z ++ [(T.L.strand s, false)]) o [] = 0) :
    T.RayFamily s (T.placedGrams R ι fine embed current s) where
  leaf dec hd Z hZ := by
    rcases hdec dec hd Z hZ with h | h
    · exact Or.inr ⟨Z, _, T.placedBranch_ofState hc hold hZ h, T.branchGram_decoder hd Z⟩
    · exact Or.inl (T.decoderGram_eq_zero h)
  empty := Or.inr ⟨[], _, T.placedBranch_unit hc hold hq s unit, T.gramOn_nil s⟩
  zero := Or.inl rfl
  copy G₁ h₁ G₂ h₂ := by
    rcases h₁ with rfl | ⟨U, F₁, hF₁, rfl⟩
    · left
      funext r r'
      simp [gramCopy]
    rcases h₂ with rfl | ⟨V, F₂, hF₂, rfl⟩
    · left
      funext r r'
      simp [gramCopy]
    exact Or.inr ⟨U ++ V, _, T.placedBranch_copy hc hold hq dup hF₁ hF₂,
      T.gramOn_append (s := s) (fun u i => F₁ u [i]) (fun u i => F₂ u [i])⟩
  wrap a ha G hG := by
    rcases hG with rfl | ⟨U, F, hF, rfl⟩
    · exact Or.inl (T.stripGram_zero s [a])
    · exact Or.inr ⟨[a] ++ (U ++ WordNode.dualWord [a]), _,
        T.placedBranch_strip hc hold (fun b hb => by rw [List.mem_singleton.mp hb]; exact ha) hF,
        T.branchGram_strip s [a] U F⟩
  finite := by
    have hX : ∀ a ∈ T.endWord s, a.1 ∈ letters := fun a ha => by
      simp only [ReplayTable.endWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact hc.strand s
    apply ((RangeMap.rays_finite hc.iso hX hX (finite _ _) (fun k k' => endRead k') (fun k _ => endRead k)
      (fun _ k' => T.valid_endRead s k') (fun k _ => T.valid_endRead s k)).insert none).subset
    rintro _ ⟨G, hG, rfl⟩
    rcases hG with rfl | ⟨U, F, hF, rfl⟩
    · left
      exact rayOf_zero
    · right
      obtain ⟨M, hM, he⟩ := T.branchGram_range hc hold adj hF
      exact ⟨M, hM, by rw [he]⟩

end Branches

end SymPlGH.Record.Direct
