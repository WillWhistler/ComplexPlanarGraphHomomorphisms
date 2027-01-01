module

public import SymPlGH.Paper.WireSystemRouteBoxes
public import SymPlGH.Decision.Even.Exist.ActualCoupons
public import SymPlGH.Decision.Even.Exist.BankFill
public import SymPlGH.Even.Direct.IslandGramPlaced
public import SymPlGH.Even.Direct.FieldDecoderRange
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.Even.EvenFieldDecoderPlaced
public import SymPlGH.Even.Direct.FoldedExtractionOfTransport
public import SymPlGH.Even.Direct.White.WhitePetalNaturalMaps
public import SymPlGH.Even.Direct.RailCoordsOf
public import SymPlGH.Even.Direct.FieldDecoderTable
public import SymPlGH.Decision.Even.Exist.CompletedBasis

/-!
# The base-vector form of a realisable vector at the wire system of the matrix of the datum

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), a vector
on a string of wires is realisable when its physical tensor, read through the coordinates of the wires and the
strands, is a nonzero multiple of the table of an actual placed gadget (a map from the empty word placed on the
ranges, `RangeMap`). This file proves Lemma 14.20(a) there: every realisable vector `ψ` on a string `Y` of wires
based at the source one is a nonzero multiple of one base-vector form `J(β_{N'} ⊗ β_N)`, for a base vector of the
right side and one of the left side, with a map `J` from the string of the two base vectors into `Y` that is itself
realisable (placed on the ranges) and commutes with the passages of both colours
(`exists_baseVectorForm_of_rangeMap`). Hence every realisable vector is a base-vector form in the sense of
`IsBaseVectorForm` and a box in the sense of `IsBox`, the zero vector included (`isBaseVectorForm_of_realisable`,
`isBox_of_realisable`), and Lemma 14.20(b) holds there: every linear combination of realisable vectors on `Y` is a
sum of at most `dim Y` base-vector forms (`exists_baseVectorForms_of_combination`).

The proof completes the vector by the two vacua (`completedCoupon_of_actual`, the two-sided completion of an
actual state) and unbends the two dual legs of the completed state, which keeps both the naturality
(`isNaturalMap_unbendLast`) and the placing on the ranges (two caps, `RangeMap.bendLast`). On words of wires the
coordinates with the strands added are those of the wires (`rangeMap_tableRail_iff`), and a map from the empty word
placed on the ranges is an actual state and conversely (`actualState_of_rangeMap`, `rangeMap_of_actualState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Decision.Even.Exist
open scoped BigOperators

section Unbend

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **A natural state unbends to a natural map**: for a magic array of passage blocks with the mates on the dual
letters, a state of `Y V^∨` natural for the passage gives the natural map `V → Y` reading the state at `y v^r`. -/
theorem isNaturalMap_unbendLast (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    {Y V : Word} (hY : MagicBlocks.OnWord letters Y) (hV : MagicBlocks.OnWord letters V) {t : List ℕ → K}
    (nat : IsNaturalState dim n h (Y ++ WordNode.dualWord V) t) :
    IsNaturalMap dim n h V Y (fun y x => t (y ++ x.reverse)) := by
  intro i j hi hj y' x vy' vx
  have sw := isNaturalState_swap M hY nat j i hj hi y' x.reverse vy' (valid_dualWord_reverse vx)
  rw [← sw, sumOver_dualWord]
  refine sumOver_congr dim V fun x' vx' => ?_
  rw [wordBlock_dualWord n h V (fun a ha => mate a (hV a ha)) i j x x' hi hj (wordValid_length vx)
    (wordValid_length vx')]
  ring

end Unbend

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (X) in
/-- A map placed on the ranges at the coordinates of the wires of the table of the route. -/
abbrev RouteWirePlaced (U V : Word) (M : List ℕ → List ℕ → (routeLetters X).K.K) : Prop :=
  RangeMap D.residuePalette (routeLetters X).ι (routeLetters X).fine
    (routeLetters X).embed (routeLetters X).current (𝕋).old.dim U V M

variable (X) in
/-- A map placed on the ranges at the coordinates of the table of the route with its strands. -/
abbrev RouteRailPlaced (U V : Word) (M : List ℕ → List ℕ → (routeLetters X).K.K) : Prop :=
  RangeMap D.residuePalette (routeLetters X).ι
    (tableRailFine (𝕋).L (routeLetters X).fine) (tableRailEmbed (𝕋).L (routeLetters X).embed)
    (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current) (𝕋).alphabet.dim U V M

theorem not_strand_of_old {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    ∀ a ∈ Y, a.1 ≠ (𝕋).L.strandL ∧ a.1 ≠ (𝕋).L.strandR :=
  fun a ha => ⟨fun e => (𝕋).physicalLetters.1 (e ▸ hY a ha), fun e => (𝕋).physicalLetters.2.1 (e ▸ hY a ha)⟩

/-- On words of wires the physical kernel at the coordinates with the strands is that at the coordinates of the
wires. -/
theorem rangeKernel_tableRail {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (M : List ℕ → List ℕ → (routeLetters X).K.K) :
    rangeKernel (tableRailFine (𝕋).L (routeLetters X).fine) (tableRailEmbed (𝕋).L (routeLetters X).embed)
      (𝕋).alphabet.dim U V M = rangeKernel (routeLetters X).fine (routeLetters X).embed (𝕋).old.dim U V M := by
  have nU := not_strand_of_old hU
  have nV := not_strand_of_old hV
  funext Y Z
  unfold rangeKernel
  rw [sumOver_dim_congr V (fun a ha => routeTable_dim_old X (routeTyping X) (hV a ha))]
  refine sumOver_congr _ _ fun o _ => ?_
  rw [sumOver_dim_congr U (fun a ha => routeTable_dim_old X (routeTyping X) (hU a ha))]
  refine sumOver_congr _ _ fun i _ => ?_
  rw [wordEmbed_tableRail _ nV, wordEmbed_tableRail _ nU]

/-- **On words of wires the coordinates with the strands are those of the wires**: a map between two words of
wires is placed on the ranges at the coordinates of the table with its strands exactly when it is at the
coordinates of the wires. -/
theorem rangeMap_tableRail_iff {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (M : List ℕ → List ℕ → (routeLetters X).K.K) :
    RouteRailPlaced X U V M ↔ RouteWirePlaced X U V M := by
  have nU := not_strand_of_old hU
  have nV := not_strand_of_old hV
  have hk := rangeKernel_tableRail hU hV M
  unfold RouteRailPlaced RouteWirePlaced RangeMap
  rw [hk, wordFine_tableRail _ nU, wordFine_tableRail _ nV, wordCurrent_tableRail _ nU,
    wordCurrent_tableRail _ nV]

/-- Every old letter of the table of the route is an actual letter. -/
theorem routeActualLetter {x : ℕ} (hx : x ∈ (𝕋).oldLetters) :
    ActualLetter D.residuePalette (routeLetters X).ι (𝕋) (routeLetters X).fine (routeLetters X).embed
      (routeLetters X).current x :=
  (routeTableInputs X).replayTable_actualLetter (route_fd X) (routeTyping X) x hx

/-- **A state placed on the ranges is actual**: a map from the empty word to a word of wires placed on the ranges
is, read as a state, an actual state of the table. -/
theorem actualState_of_rangeMap {V : Word} (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters)
    {M : List ℕ → List ℕ → (routeLetters X).K.K} (h : RouteWirePlaced X [] V M) :
    (routeLetters X).ActualState V (fun o => M o []) := by
  obtain ⟨G, c, hc, hG⟩ := h
  refine ⟨G, c⁻¹, inv_ne_zero hc, fun o vo => ?_⟩
  have iso : ∀ x ∈ (𝕋).oldLetters, ∀ a b, a < (𝕋).old.dim x → b < (𝕋).old.dim x →
      ∑ c : Fin ((routeLetters X).fine x).length → (Fin q ⊕ Fin q),
        star ((routeLetters X).embed x a (List.ofFn c)) * (routeLetters X).embed x b (List.ofFn c) =
          if a = b then 1 else 0 :=
    fun x hx a b ha hb => (routeActualLetter hx).isometry a b ha hb
  unfold compress
  simp only [hG]
  rw [← compress_rangeKernel iso (U := []) (by simp) hV M o [] vo List.Forall₂.nil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

/-- **An actual state is placed on the ranges**, as a map from the empty word. -/
theorem rangeMap_of_actualState {V : Word} (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters)
    {e : List ℕ → (routeLetters X).K.K} (h : (routeLetters X).ActualState V e) :
    RouteWirePlaced X [] V (fun o _ => e o) := by
  obtain ⟨G, σ, hσ, hG⟩ := h
  have rc := (routeTableInputs X).replayTable_railCoords (route_fd X) (routeTyping X)
  have proj : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) →
      RouteWirePlaced X W W (fun o i => if o = i then 1 else 0) := fun W hW =>
    RangeMap.projector rc.empty (fun x hx => (routeActualLetter hx).currentLength)
      (fun x hx => (routeActualLetter hx).projection) W hW
  have P := (RangeMap.ofCompress G (proj [] (by simp)) (proj V hV)).smul hσ
  exact P.congr_valid fun o i vo vi => by cases vi; exact (hG o vo).symm

/-- The vacuum coupon of a current of a bank, on the dual of its letter, is the flagged vacuum of the current. -/
theorem coupon_vacuum (s : Bool) (M : TableBank DL DR s) (l : List ℕ) :
    (𝕋).old.coupon (EvenTableInputs.labelNumber
        (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) []
      [((routeExtraction X).vacLetter (EvenTableInputs.labelNumber
        (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))), true)] l [] =
      (routeLetters X).strandVacuum s M l := by
  rw [routeExtraction_vacLetter X s M]
  exact ((routeTableInputs X).tableCoupon_vacuum_strandVac s M _ rfl l).trans
    ((routeLetters X).strandVac_bankN s M l)

/-- **Lemma 14.20(a) at the matrix of the datum: the base-vector form of a realisable vector.** Let `ψ` be a
realisable vector on a string `Y` of wires based at the source one: its physical tensor, read through the
coordinates of the table with its strands, is a nonzero multiple of the table of an actual placed gadget. Then there
are a base vector `β_{N'}` of the right side and a base vector `β_N` of the left side and a map `J` from their string
`N'^∨ N^∨` into `Y` that is realisable (placed on the ranges) and commutes with the passages of both colours, such
that `ψ` is a nonzero multiple of `J(β_{N'} ⊗ β_N)`. -/
theorem exists_baseVectorForm_of_rangeMap {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K}
    (real : RouteRailPlaced X [] Y (fun o _ => ψ o)) :
    ∃ ωR ∈ (𝕋).vacua true, ∃ ωL ∈ (𝕋).vacua false, ∃ J : List ℕ → List ℕ → (routeLetters X).K.K,
      RouteRailPlaced X (baseWord X [ωR, ωL]) Y J ∧
      (∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X [ωR, ωL]) Y J) ∧
      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ ∀ y, Valid (𝕋).old.dim Y y →
        ψ y = c * sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun b => J y b * baseState X [ωR, ωL] b) := by
  have act := actualState_of_rangeMap hY ((rangeMap_tableRail_iff (by simp) hY _).mp real)
  obtain ⟨a, b, e, σ, hσ, hact, hnat, law⟩ := completedCoupon_of_actual hY based act
  set ωL := EvenTableInputs.labelNumber
    (.vacuum false a : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) with hωL
  set ωR := EvenTableInputs.labelNumber
    (.vacuum true b : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) with hωR
  have memL : ωL ∈ (𝕋).vacua false := (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) false a
  have mem_r : ωR ∈ (𝕋).vacua true := (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) true b
  have oldL : (routeLetters X).bankN false a ∈ (𝕋).oldLetters := by
    rw [← routeExtraction_vacLetter X false a]; exact (routeExtraction X).letterOld false ωL memL
  have oldR : (routeLetters X).bankN true b ∈ (𝕋).oldLetters := by
    rw [← routeExtraction_vacLetter X true b]; exact (routeExtraction X).letterOld true ωR mem_r
  have hw : baseWord X [ωR, ωL] =
      [((routeLetters X).bankN true b, true), ((routeLetters X).bankN false a, true)] := by
    simp only [baseWord, List.map_cons, List.map_nil, hωL, hωR]
    rw [routeExtraction_vacLetter X true b, routeExtraction_vacLetter X false a]
  have hd : WordNode.dualWord (baseWord X [ωR, ωL]) =
      [((routeLetters X).bankN false a, false), ((routeLetters X).bankN true b, false)] := by
    rw [hw]; simp [WordNode.dualWord]
  have oldB : ∀ x ∈ baseWord X [ωR, ωL], x.1 ∈ (𝕋).oldLetters := by
    rw [hw]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [oldR, oldL]
  -- the map: the completed state with its two dual legs unbent
  refine ⟨ωR, mem_r, ωL, memL, fun y x => e (y ++ x.reverse), ?_, fun s => ?_, σ⁻¹, inv_ne_zero hσ,
    fun y vy => ?_⟩
  · -- realisable: two caps
    have rc := (routeTableInputs X).replayTable_railCoords (route_fd X) (routeTyping X)
    have iso : ∀ x ∈ (𝕋).oldLetters, ∀ a b, a < (𝕋).old.dim x → b < (𝕋).old.dim x →
        ∑ c : Fin ((routeLetters X).fine x).length → (Fin q ⊕ Fin q),
          star ((routeLetters X).embed x a (List.ofFn c)) * (routeLetters X).embed x b (List.ofFn c) =
            if a = b then 1 else 0 :=
      fun x hx a b ha hb => (routeActualLetter hx).isometry a b ha hb
    have cl : ∀ x ∈ (𝕋).oldLetters, ((routeLetters X).current x).length = ((routeLetters X).fine x).length :=
      fun x hx => (routeActualLetter hx).currentLength
    have pr := fun x (hx : x ∈ (𝕋).oldLetters) => (routeActualLetter hx).projection
    have hYL : ∀ x ∈ Y ++ [((routeLetters X).bankN false a, false)], x.1 ∈ (𝕋).oldLetters := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hY x h
      · rw [List.mem_singleton.mp h]; exact oldL
    have S0 : RouteWirePlaced X [] ((Y ++ [((routeLetters X).bankN false a, false)]) ++
        [((routeLetters X).bankN true b, false)]) (fun o _ => e o) := by
      rw [List.append_assoc]
      exact rangeMap_of_actualState (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact hY x h
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          exacts [oldL, oldR]) hact
    have S1 := RangeMap.bendLast rc.empty cl pr iso (V := []) (by simp) hYL oldR S0
    have S2 := RangeMap.bendLast rc.empty cl pr iso (V := [((routeLetters X).bankN true b, true)])
      (x := ((routeLetters X).bankN false a, false)) (by simpa using oldR) hY oldL S1
    have S3 : RouteWirePlaced X (baseWord X [ωR, ωL]) Y (fun y x => e (y ++ x.reverse)) := by
      rw [hw]
      refine S2.congr_valid fun o i _ vi => ?_
      obtain ⟨u, v, rfl⟩ : ∃ u v, i = [u, v] := by
        rcases vi with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
        exact ⟨_, _, rfl⟩
      simp
    exact (rangeMap_tableRail_iff oldB hY _).mpr S3
  · -- natural for both colours
    have nat' : IsNaturalState (𝕋).old.dim (𝕋).q ((𝕋).pass s) (Y ++ WordNode.dualWord (baseWord X [ωR, ωL])) e := by
      rw [hd]; exact hnat s
    exact isNaturalMap_unbendLast ((𝕋).magic s) ((𝕋).mate s) hY oldB nat'
  · -- the value at the two base vectors
    have key : sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun x => e (y ++ x.reverse) * baseState X [ωR, ωL] x) =
        σ * ψ y := by
      rw [← law y vy, hw]
      show ∑ u : Fin ((𝕋).old.dim ((routeLetters X).bankN true b)),
          ∑ v : Fin ((𝕋).old.dim ((routeLetters X).bankN false a)),
            e (y ++ [u.val, v.val].reverse) * baseState X [ωR, ωL] [u.val, v.val] = _
      simp only [baseState, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, mul_one,
        hωL, hωR]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [coupon_vacuum true b [u.val], coupon_vacuum false a [v.val]]
      simp only [EvenTableLetters.strandVacuum]
      ring
    rw [key]
    field_simp

/-- A constant times a base-vector form is a base-vector form. -/
theorem IsBaseVectorForm.const_mul {Y : Word} {φ : List ℕ → (routeLetters X).K.K} (h : IsBaseVectorForm X Y φ)
    (c : (routeLetters X).K.K) : IsBaseVectorForm X Y fun y => c * φ y := by
  obtain ⟨oR, oL, J, hR, hL, nat, val⟩ := h
  refine ⟨oR, oL, fun y b => c * J y b, hR, hL, fun s => isNaturalMap_const_mul c (nat s), fun y vy => ?_⟩
  show c * φ y = sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList))
    (fun b => c * J y b * baseState X (oR.toList ++ oL.toList) b)
  rw [val y vy, ← sumOver_mul_left]
  exact sumOver_congr _ _ fun b _ => by ring

/-- **A realisable vector is a base-vector form** (Lemma 14.20(a), with the constant taken into the map): a vector
on a string of wires based at the source one that is zero, or whose physical tensor is a nonzero multiple of the
table of an actual placed gadget, is a base-vector form `J(β_{N'} ⊗ β_N)`. -/
theorem isBaseVectorForm_of_realisable {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K}
    (real : RouteRailPlaced X [] Y (fun o _ => ψ o) ∨
      ∀ o i, Valid (𝕋).alphabet.dim Y o → Valid (𝕋).alphabet.dim [] i → ψ o = 0) :
    IsBaseVectorForm X Y ψ := by
  rcases real with real | zero
  · obtain ⟨ωR, hR, ωL, hL, J, -, nat, c, -, val⟩ := exists_baseVectorForm_of_rangeMap hY based real
    refine ⟨some ωR, some ωL, fun y b => c * J y b, fun ω h => Option.mem_some_iff.mp h ▸ hR,
      fun ω h => Option.mem_some_iff.mp h ▸ hL, fun s => isNaturalMap_const_mul c (nat s), fun y vy => ?_⟩
    show ψ y = sumOver (𝕋).old.dim (baseWord X [ωR, ωL]) (fun b => c * J y b * baseState X [ωR, ωL] b)
    rw [val y vy, ← sumOver_mul_left]
    exact sumOver_congr _ _ fun b _ => by ring
  · refine ⟨none, none, fun _ _ => 0, by simp, by simp,
      fun s i j _ _ y' x _ _ => by simp only [mul_zero, zero_mul, sumOver_zero_fn],
      fun y vy => ?_⟩
    have vy' : Valid (𝕋).alphabet.dim Y y :=
      valid_dim_congr (fun a ha => (routeTable_dim_old X (routeTyping X) (hY a ha)).symm) vy
    simp [zero y [] vy' List.Forall₂.nil, baseWord, sumOver]

/-- **Every realisable vector is a box** in the sense of the finite sums of base-vector forms. -/
theorem isBox_of_realisable {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {ψ : List ℕ → (routeLetters X).K.K}
    (real : RouteRailPlaced X [] Y (fun o _ => ψ o) ∨
      ∀ o i, Valid (𝕋).alphabet.dim Y o → Valid (𝕋).alphabet.dim [] i → ψ o = 0) :
    IsBox X Y ψ :=
  (isBaseVectorForm_of_realisable hY based real).is_box

/-- **Lemma 14.20(b) at the matrix of the datum**: every linear combination of realisable vectors on a string `Y`
of wires based at the source one is a sum of at most `dim Y` base-vector forms. -/
theorem exists_baseVectorForms_of_combination {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (based : PathChain (𝕋).letterPath 1 Y) {m : ℕ} (es : Fin m → List ℕ → (routeLetters X).K.K)
    (real : ∀ k, RouteRailPlaced X [] Y (fun o _ => es k o) ∨
      ∀ o i, Valid (𝕋).alphabet.dim Y o → Valid (𝕋).alphabet.dim [] i → es k o = 0)
    (κ : Fin m → (routeLetters X).K.K) {ψ : List ℕ → (routeLetters X).K.K}
    (hψ : ∀ y, Valid (𝕋).old.dim Y y → ψ y = ∑ k, κ k * es k y) :
    ∃ forms : List (List ℕ → (routeLetters X).K.K), forms.length ≤ (SymPlGH.Decision.Even.Cert.dimsOf (𝕋).old.dim Y).prod ∧
      (∀ φ ∈ forms, IsBaseVectorForm X Y φ) ∧ ∀ y, Valid (𝕋).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum := by
  classical
  let Realisable : (List ℕ → (routeLetters X).K.K) → Prop := fun e =>
    RouteRailPlaced X [] Y (fun o _ => e o) ∨
      ∀ o i, Valid (𝕋).alphabet.dim Y o → Valid (𝕋).alphabet.dim [] i → e o = 0
  let res : (List ℕ → (routeLetters X).K.K) →ₗ[(routeLetters X).K.K]
      (WordAssign (𝕋).old.dim Y → (routeLetters X).K.K) :=
    { toFun := fun f t => f (WordAssign.toList Y t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : Set (WordAssign (𝕋).old.dim Y → (routeLetters X).K.K) := {v | ∃ e, Realisable e ∧ v = res e}
  obtain ⟨Bs, hBS, hBspan, hBli⟩ := exists_linearIndependent (routeLetters X).K.K S
  have hBfin : Bs.Finite := hBli.set_finite_of_isNoetherian
  let _ : Fintype Bs := hBfin.fintype
  have hcard : Fintype.card Bs ≤ (SymPlGH.Decision.Even.Cert.dimsOf (𝕋).old.dim Y).prod := by
    have h := hBli.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, card_wordAssign] at h
  have hres : res ψ = ∑ k, κ k • res (es k) := by
    funext t
    obtain ⟨y, vy, ey⟩ : ∃ y, Valid (𝕋).old.dim Y y ∧ WordAssign.toList Y t = y :=
      ⟨_, WordAssign.valid_toList Y t, rfl⟩
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ey]
    exact hψ y vy
  have hmem : res ψ ∈ Submodule.span (routeLetters X).K.K Bs := by
    rw [hBspan, hres]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨es k, real k, rfl⟩)
  obtain ⟨c, hsum⟩ := (Submodule.mem_span_iff_of_fintype).1 hmem
  choose e he hge using fun b : Bs => hBS b.2
  refine ⟨(Finset.univ : Finset Bs).toList.map fun b => fun y => c b * e b y, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ]
    exact hcard
  · intro φ hφ
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hφ
    exact (isBaseVectorForm_of_realisable hY based (he b)).const_mul (c b)
  · intro y vy
    obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vy
    rw [List.map_map, Finset.sum_map_toList]
    have ht := congrFun hsum t
    rw [Finset.sum_apply] at ht
    change _ = res ψ t at ht
    change res ψ t = _
    rw [← ht]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hge b]
    rfl

end Route

end SymPlGH.Paper.WireSystemRoute
