module

public import SymPlGH.Even.Direct.IslandRanges

/-!
# The response of an island state to the passage of its strand

Lemma 14.20 (the reader channel of a filled state), Lemma 14.22 and Section 42. The island state `ψ`
of a contour word `Y`, inserted at one port of the passage of the strand
`A_s` through `Y`, is an actual placed operator from the strand to `Y` followed by the strand (`responseRange`): read at
the colour `x` of its input and `z` of its output strand port and at a colouring of `Y`, it is a nonzero multiple of
`Σ_(y') E^Y_(y') Σ_v h^Y_(z x)(y', v) ψ(v)` (`exists_responseOperator`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'}

omit [StarRing K'] in
/-- **A placed map is read by an actual placed operator on any words with the same lists** (Theorem 14.1). -/
theorem PlacedMap.toOperator {u v : List Bool} {pu pv : List R.PortCurrent} {F : List (Fin q ⊕ Fin q) → List (Fin q ⊕ Fin q) → K'}
    (h : PlacedMap R ι u v pu pv F) {a b : ℕ} (u' : Fin a → Bool) (v' : Fin b → Bool) (pu' : Fin a → R.PortCurrent)
    (pv' : Fin b → R.PortCurrent) (hu : List.ofFn u' = u) (hv : List.ofFn v' = v) (hpu : List.ofFn pu' = pu)
    (hpv : List.ofFn pv' = pv) :
    ∃ (G : MarkedRectangularOperator R u' v' pu' pv') (c : K'), c ≠ 0 ∧
      ∀ y z, ι (G.table y z) = c * F (List.ofFn y) (List.ofFn z) := by
  subst hu hv hpu hpv
  obtain ⟨G, c, hc, hG⟩ := h
  have ha : a = (List.ofFn u').length := by simp
  have hb : b = (List.ofFn v').length := by simp
  have hcur : ∀ {n m : ℕ} (p : Fin n → R.PortCurrent) (k : n = m),
      (currentAt R (List.ofFn p) : Fin m → R.PortCurrent) ∘ Fin.cast k = p := by
    intro n m p k
    funext i
    simp [currentAt, List.getD_eq_getElem?_getD]
  refine ⟨recastOperator G ha hb (funext fun i => by simp) (funext fun i => by simp) (hcur pu' ha) (hcur pv' hb),
    c, hc, fun y z => ?_⟩
  rw [recastOperator_table, hG, ofFn_comp_cast, ofFn_comp_cast]

variable {T : ReplayTable K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent} {letters : List ℕ}

/-- The coordinate matrix of the response of a state `ψ` of `Y` to the passage of the strand `A_s`: at the output
`y' ++ [z]` and the input `[x]`, `Σ_v h^Y_(z x)(y', v) ψ(v)`. -/
def responseMatrix (T : ReplayTable K') (s : Bool) (Y : Word) (ψ : List ℕ → K') (o i : List ℕ) : K' :=
  sumOver T.alphabet.dim Y fun v =>
    wordBlock T.q (T.pass s) Y (o.getD Y.length 0) (i.headD 0) (o.take Y.length) v * ψ v

/-- **The response of a state to the passage of its strand is placed on the ranges** (Lemma 14.20): the state beside
the strand, then the passage of the strand through its word. -/
theorem responseRange (hc : RailCoords R ι T fine embed current letters) (s : Bool) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters) {ψ : List ℕ → K'}
    (hψ : RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [] Y (fun o _ => ψ o)) :
    RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current) T.alphabet.dim
      [(T.L.strand s, false)] (Y ++ [(T.L.strand s, false)]) (responseMatrix T s Y ψ) := by
  have hA := hc.strand s
  have lA : ∀ a ∈ [(T.L.strand s, false)], a.1 ∈ letters := by simpa using hA
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => (hY a ha).1
  have Par := RangeMap.parallel hc.currentLength lA lA (fun a ha => by simp at ha) lY
    (RangeMap.projector hc.empty hc.currentLength hc.projection [(T.L.strand s, false)] lA) hψ
  rw [List.append_nil] at Par
  have P := passRange s hA hc.empty hc.currentLength hc.projection hc.iso (hc.cross s) Y hY
  have S := RangeMap.series hc.iso (V := (T.L.strand s, false) :: Y) (fun a ha => by
    rcases List.mem_cons.mp ha with rfl | h
    exacts [hA, lY a h]) Par P
  refine S.congr_valid fun o i vo vi => ?_
  obtain ⟨x, hx, rfl⟩ : ∃ x, x < T.alphabet.dim (T.L.strand s) ∧ i = [x] := by
    rcases vi with _ | ⟨h, _ | _⟩
    exact ⟨_, h, rfl⟩
  obtain ⟨y', jl, rfl, vy', vj⟩ : ∃ y' jl, o = y' ++ jl ∧ Valid T.alphabet.dim Y y' ∧
      Valid T.alphabet.dim [(T.L.strand s, false)] jl :=
    ⟨o.take Y.length, o.drop Y.length, (List.take_append_drop _ _).symm, vo.take_append, vo.drop_append⟩
  obtain ⟨z, rfl⟩ : ∃ z, jl = [z] := by
    rcases vj with _ | ⟨_, _ | _⟩
    exact ⟨_, rfl⟩
  have ly : y'.length = Y.length := vy'.length_eq.symm
  simp only [sumOver, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.length_singleton]
  rw [Finset.sum_eq_single ⟨x, hx⟩ (fun b _ hb => by
      have : ¬ [b.val] = [x] := fun h => hb (Fin.ext (by simpa using h))
      simp [this, sumOver_eq_sum_wordAssign]) (by simp)]
  simp only [↓reduceIte, one_mul, wordPassMatrix, responseMatrix, List.headD_cons, List.tail_cons]

/-- **The response is an actual placed operator** (Lemma 14.20): from the strand port to the physical word of `Y`
followed by the strand port, read at the strand colours `x` (input) and `z` (output) and a colouring of `Y` as a
nonzero multiple of `Σ_(y') E^Y_(y') M(y' ++ [z], [x])`, `M` the coordinate matrix of the response. -/
theorem exists_responseOperator (hc : RailCoords R ι T fine embed current letters) (hq : T.q = q) (s : Bool)
    (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ letters ∧ a.1 ∈ T.oldLetters) {ψ : List ℕ → K'}
    (hψ : RangeMap R ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim [] Y (fun o _ => ψ o)) :
    ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (Fin.snoc (wordFine (tableRailFine T.L fine) Y).get s)
        (fun _ => 0) (Fin.snoc (currentAt R (wordCurrent R (tableRailCurrent R T.L current) Y)) 0)) (c : K'), c ≠ 0 ∧
      ∀ (yn : Fin (wordFine (tableRailFine T.L fine) Y).length → (Fin q ⊕ Fin q)) (z x : Fin q),
        ι (G.table (Fin.snoc yn (strandColour s z)) (fun _ => strandColour s x)) =
          c * sumOver T.alphabet.dim Y (fun o => wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) Y o
            (List.ofFn yn) * responseMatrix T s Y ψ (o ++ [z.val]) [x.val]) := by
  have lY : ∀ a ∈ Y, a.1 ∈ letters := fun a ha => (hY a ha).1
  have sF : orFine (tableRailFine T.L fine) (T.L.strand s, false) = [s] := by
    simp [orFine, tableRailFine_strand T.L fine hc.strandsApart]
  have sC : orCurrent R (tableRailCurrent R T.L current) (T.L.strand s, false) = [0] := by
    simp [orCurrent, tableRailCurrent_strand T.L current]
  have hcY := wordCurrent_length hc.currentLength Y lY
  have e1 : List.ofFn (fun _ : Fin 1 => s) = wordFine (tableRailFine T.L fine) [(T.L.strand s, false)] := by
    simp [wordFine, sF]
  have e2 : List.ofFn (Fin.snoc (wordFine (tableRailFine T.L fine) Y).get s : Fin _ → Bool) =
      wordFine (tableRailFine T.L fine) (Y ++ [(T.L.strand s, false)]) := by
    rw [ofFn_snoc', List.ofFn_get, wordFine_append]
    simp [wordFine, sF]
  have e3 : List.ofFn (fun _ : Fin 1 => (0 : R.PortCurrent)) =
      wordCurrent R (tableRailCurrent R T.L current) [(T.L.strand s, false)] := by
    simp [wordCurrent, sC]
  have e4 : List.ofFn (Fin.snoc (currentAt R (wordCurrent R (tableRailCurrent R T.L current) Y)) 0 :
      Fin ((wordFine (tableRailFine T.L fine) Y).length + 1) → R.PortCurrent) =
      wordCurrent R (tableRailCurrent R T.L current) (Y ++ [(T.L.strand s, false)]) := by
    rw [ofFn_snoc', ofFn_currentAt_eq _ hcY, wordCurrent_append]
    simp [wordCurrent, sC]
  obtain ⟨G, c, hc₀, hG⟩ := (responseRange hc s Y hY hψ).toOperator (fun _ => s)
    (Fin.snoc (wordFine (tableRailFine T.L fine) Y).get s) (fun _ => 0)
    (Fin.snoc (currentAt R (wordCurrent R (tableRailCurrent R T.L current) Y)) 0) e1 e2 e3 e4
  refine ⟨G, c, hc₀, fun yn z x => ?_⟩
  rw [hG, ofFn_snoc']
  congr 1
  have sE : ∀ (j : ℕ) (cl : Fin q ⊕ Fin q),
      wordEmbed (tableRailFine T.L fine) (tableRailEmbed T.L embed) [(T.L.strand s, false)] [j] [cl] =
        if ∃ h : j < q, cl = strandColour s ⟨j, h⟩ then 1 else 0 := by
    intro j cl
    simp [wordEmbed, orEmbed, sF, tableRailEmbed_strand T.L embed hc.strandsApart]
  have dA : T.alphabet.dim (T.L.strand s, false).1 = q := by rw [← hq]; exact T.dim_strand s
  have hz : z.val < T.alphabet.dim (T.L.strand s, false).1 := by rw [dA]; exact z.isLt
  have hx : x.val < T.alphabet.dim (T.L.strand s, false).1 := by rw [dA]; exact x.isLt
  have one : List.ofFn (fun _ : Fin 1 => strandColour s x) = [strandColour s x] := by simp
  unfold rangeKernel
  rw [one, sumOver_append_word]
  refine sumOver_congr _ _ fun o vo => ?_
  have lo : o.length = Y.length := vo.length_eq.symm
  simp only [sumOver]
  rw [Finset.sum_eq_single ⟨z.val, hz⟩ ?_ (by simp), Finset.sum_eq_single ⟨x.val, hx⟩ ?_ (by simp)]
  · rw [wordEmbed_append_length _ _ o _ _ _ lo (by simp), sE, sE]
    simp
  · intro b _ hb
    have : ¬ ∃ h : b.val < q, strandColour s x = strandColour s ⟨b.val, h⟩ := by
      rintro ⟨h, e⟩
      apply hb
      ext
      cases s <;> simp [strandColour, Fin.ext_iff] at e <;> simp [e]
    simp [sE, this]
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [wordEmbed_append_length _ _ o _ _ _ lo (by simp), sE]
    have : ¬ ∃ h : b.val < q, strandColour s z = strandColour s ⟨b.val, h⟩ := by
      rintro ⟨h, e⟩
      apply hb
      ext
      cases s <;> simp [strandColour, Fin.ext_iff] at e <;> simp [e]
    simp [this]

end SymPlGH.Record.Direct
