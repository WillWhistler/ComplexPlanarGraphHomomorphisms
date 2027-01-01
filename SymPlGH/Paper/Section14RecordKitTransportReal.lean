module

public import SymPlGH.Paper.WireSystemRealisableLaws
public import SymPlGH.Even.Direct.Table.TableTransportRoute
public import SymPlGH.Even.Direct.FoldedExtractionOfTable
public import SymPlGH.Even.Direct.White.WhitePetalFuseFactors

/-!
# The transports of the table are realisable maps

At the matrix of the datum the transport `β : X M → N X` of a current through a string of wires is the fold of the
letter transports, each zero or a nonzero multiple of the compression of a placed gadget. So:

* every letter transport is a realisable map (`isRealisableMap_letterTransport`);
* the transport through a string is realisable, by series and parallel composition of the letter transports with
  identities (`isRealisableMap_transportFold`, `isRealisableMap_transportCoupon`);
* a realisable map with its output current bent to the input and its input current bent to the output, by the
  pairing and the cup of the current, is realisable (`IsRealisableMap.bendOutHead`, `IsRealisableMap.bendInLast`);
  so is the bent transport `τ` that carries the vacuum of a factor across a string (`isRealisableMap_tauG`).

Lemma 14.13 (Step 7), the paragraph "Boxes" of the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open scoped BigOperators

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

/-! ## The letter transports -/

/-- **Every letter transport of the table is a realisable map**: zero, or a nonzero multiple of the
compression of a placed gadget. -/
theorem isRealisableMap_letterTransport (y : Letter) (hy : y.1 ∈ (𝕋).oldLetters) (M : ℕ)
    (hM : M ∈ (𝕋).oldLetters) :
    IsRealisableMap X [y, (M, false)] [((routeLetters X).letterTr y M, false), y]
      ((routeLetters X).letterTransportEntry y M) := by
  have hN : (routeLetters X).letterTr y M ∈ (𝕋).oldLetters := (routeLetters X).letterTr_oldLetters y M hM
  have hU : ∀ a ∈ [y, (M, false)], a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    exacts [hy, hM]
  have hV : ∀ a ∈ [((routeLetters X).letterTr y M, false), y], a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    exacts [hN, hy]
  rcases (routeLetters X).letterTransportEntry_zero_or_actual y hy M with h | ⟨G, c, hc, hG⟩
  · exact Or.inr fun o i _ _ => by rw [h]; rfl
  · have rc := (routeTableInputs X).replayTable_railCoords (route_fd X) (routeTyping X)
    have proj : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) →
        RouteWirePlaced X W W (fun o i => if o = i then 1 else 0) := fun W hW =>
      RangeMap.projector rc.empty (fun x hx => (routeActualLetter hx).currentLength)
        (fun x hx => (routeActualLetter hx).projection) W hW
    have P := (RangeMap.ofCompress G (proj _ hU) (proj _ hV)).smul hc
    exact Or.inl ((rangeMap_tableRail_iff hU hV _).mpr (P.congr_valid fun o i vo vi => (hG o i vo vi).symm))

/-! ## The transport through a string -/

/-- A sum over the assignments of a word whose first letter is fixed by a Kronecker delta. -/
theorem sum_delta_head {K : Type} [CommRing K] {d : ℕ} {a : ℕ} (ha : a < d) (g : ℕ → K) :
    ∑ b : Fin d, (if b.val = a then (1 : K) else 0) * g b.val = g a := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ a := fun e => hb (Fin.ext e)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The transport of a current through a string of wires is realisable**: the fold of the letter
transports, `β_{x X, M} = (β_{x, N'} ⊗ 1_X)(1_x ⊗ β_{X, M})`, a series of parallel products of realisable maps. -/
theorem isRealisableMap_transportFold : ∀ (Y : Word) (M : ℕ), (∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) →
    M ∈ (𝕋).oldLetters →
    IsRealisableMap X (Y ++ [(M, false)]) ((trW (routeLetters X).letterTr Y M, false) :: Y)
      (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M)
  | [], M, _, hM => by
      refine (isRealisableMap_identity [(M, false)] (by simpa using hM)).congr_valid fun o i _ _ => ?_
      rfl
  | x :: Y, M, hY, hM => by
      have hx : x.1 ∈ (𝕋).oldLetters := hY x List.mem_cons_self
      have hY' : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters := fun a ha => hY a (List.mem_cons_of_mem x ha)
      have hN' : trW (routeLetters X).letterTr Y M ∈ (𝕋).oldLetters :=
        TransportLabel.trW_mem (routeLetters X).letterTr {x | x ∈ (routeLetters X).oldLetters}
          (fun y M hM => (routeLetters X).letterTr_oldLetters y M hM) Y M hM
      have hN : (routeLetters X).letterTr x (trW (routeLetters X).letterTr Y M) ∈ (𝕋).oldLetters :=
        (routeLetters X).letterTr_oldLetters x _ hN'
      have wx : ∀ a ∈ [x], a.1 ∈ (𝕋).oldLetters := by simpa using hx
      have wYM : ∀ a ∈ Y ++ [(M, false)], a.1 ∈ (𝕋).oldLetters := fun a ha =>
        (List.mem_append.1 ha).elim (hY' a) (by simpa using fun e : a = (M, false) => e ▸ hM)
      have wNY : ∀ a ∈ (trW (routeLetters X).letterTr Y M, false) :: Y, a.1 ∈ (𝕋).oldLetters := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | h
        exacts [hN', hY' a h]
      have wxN : ∀ a ∈ [x, (trW (routeLetters X).letterTr Y M, false)], a.1 ∈ (𝕋).oldLetters := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [hx, hN']
      have wNx : ∀ a ∈ [((routeLetters X).letterTr x (trW (routeLetters X).letterTr Y M), false), x],
          a.1 ∈ (𝕋).oldLetters := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [hN, hx]
      have wmid : ∀ a ∈ [x] ++ ((trW (routeLetters X).letterTr Y M, false) :: Y), a.1 ∈ (𝕋).oldLetters :=
        fun a ha => (List.mem_append.1 ha).elim (wx a) (wNY a)
      have S1 := IsRealisableMap.parallel wx wx wYM wNY (isRealisableMap_identity [x] wx)
        (isRealisableMap_transportFold Y M hY' hM)
      have S2 := IsRealisableMap.parallel wxN wNx hY' hY'
        (isRealisableMap_letterTransport x hx _ hN') (isRealisableMap_identity Y hY')
      have S := IsRealisableMap.series wmid S1 S2
      refine S.congr_valid fun o i vo vi => ?_
      obtain ⟨n, a', o', rfl⟩ : ∃ n a' o', o = n :: a' :: o' := by
        rcases vo with _ | ⟨_, vo⟩
        rcases vo with _ | ⟨_, _⟩
        exact ⟨_, _, _, rfl⟩
      obtain ⟨a, i', rfl, ha⟩ : ∃ a i', i = a :: i' ∧ a < (𝕋).alphabet.dim x.1 := by
        rcases vi with _ | ⟨ha, _⟩
        exact ⟨_, _, rfl, ha⟩
      have vo' : Valid (𝕋).alphabet.dim Y o' := by
        rcases vo with _ | ⟨_, vo⟩
        rcases vo with _ | ⟨_, vo⟩
        exact vo
      rw [(𝕋).sumOver_old_dim _ wmid]
      show ∑ b : Fin ((routeLetters X).dim x.1), ∑ c : Fin ((routeLetters X).dim (trW (routeLetters X).letterTr Y M)),
          sumOver (routeLetters X).dim Y (fun z =>
            ((routeLetters X).letterTransportEntry x (trW (routeLetters X).letterTr Y M) [n, a'] [b.val, c.val] *
              (if o' = z then 1 else 0)) *
            ((if [b.val] = [a] then 1 else 0) *
              tableTransportFold (routeLetters X).dim (routeLetters X).letterTr
                (routeLetters X).letterTransportEntry Y M (c.val :: z) i')) = _
      have vo'' : Valid (routeLetters X).dim Y o' := (𝕋).valid_old_dim hY' vo'
      have ha' : a < (routeLetters X).dim x.1 := by
        have e := routeTable_dim_old X (routeTyping X) hx
        rw [e] at ha; exact ha
      simp only [tableTransportFold]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have inner : ∀ b : Fin ((routeLetters X).dim x.1), sumOver (routeLetters X).dim Y (fun z =>
            ((routeLetters X).letterTransportEntry x (trW (routeLetters X).letterTr Y M) [n, a'] [b.val, c.val] *
              (if o' = z then 1 else 0)) *
            ((if [b.val] = [a] then 1 else 0) *
              tableTransportFold (routeLetters X).dim (routeLetters X).letterTr
                (routeLetters X).letterTransportEntry Y M (c.val :: z) i')) =
          (if b.val = a then 1 else 0) *
            ((routeLetters X).letterTransportEntry x (trW (routeLetters X).letterTr Y M) [n, a'] [b.val, c.val] *
              tableTransportFold (routeLetters X).dim (routeLetters X).letterTr
                (routeLetters X).letterTransportEntry Y M (c.val :: o') i') := by
        intro b
        rw [← MagicBlocks.sumOver_delta (routeLetters X).dim Y o' vo'' (fun z =>
          (if b.val = a then 1 else 0) *
            ((routeLetters X).letterTransportEntry x (trW (routeLetters X).letterTr Y M) [n, a'] [b.val, c.val] *
              tableTransportFold (routeLetters X).dim (routeLetters X).letterTr
                (routeLetters X).letterTransportEntry Y M (c.val :: z) i'))]
        refine sumOver_congr _ _ fun z _ => ?_
        simp only [List.cons.injEq, and_true]
        ring
      rw [Finset.sum_congr rfl fun b _ => inner b]
      exact sum_delta_head ha' (fun b => (routeLetters X).letterTransportEntry x (trW (routeLetters X).letterTr Y M)
        [n, a'] [b, c.val] * tableTransportFold (routeLetters X).dim (routeLetters X).letterTr
          (routeLetters X).letterTransportEntry Y M (c.val :: o') i')

/-- **The transport coupon of the table through a string is realisable**. -/
theorem isRealisableMap_transportCoupon (Y : Word) (M : ℕ) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (hM : M ∈ (𝕋).oldLetters) :
    IsRealisableMap X (Y ++ [(M, false)]) ((trW (routeLetters X).letterTr Y M, false) :: Y)
      ((𝕋).old.coupon (𝕋).transportLabel (Y ++ [(M, false)]) ((trW (routeLetters X).letterTr Y M, false) :: Y)) := by
  rw [(routeTableInputs X).transportCoupon_map (route_fd X) (routeTyping X) rfl Y M]
  exact isRealisableMap_transportFold Y M hY hM

/-! ## Bending the currents -/

/-- **The output current at the head of a realisable map bends to the head of its input**: for a realisable map
`β : U → N V`, the map `N^∨ U → V` reading `β(n v; u)` at `(v; n u)`, the series of `1 ⊗ β` with the pairing of
`N^∨ N`, is realisable. -/
theorem IsRealisableMap.bendOutHead {U V : Word} {N : ℕ} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (hN : N ∈ (𝕋).oldLetters)
    {β : List ℕ → List ℕ → (routeLetters X).K.K} (h : IsRealisableMap X U ((N, false) :: V) β) :
    IsRealisableMap X ((N, true) :: U) V fun o i => β (i.take 1 ++ o) (i.drop 1) := by
  have wt : ∀ a ∈ [(N, true)], a.1 ∈ (𝕋).oldLetters := by simpa using hN
  have wf : ∀ a ∈ [(N, false)], a.1 ∈ (𝕋).oldLetters := by simpa using hN
  have wNV : ∀ a ∈ (N, false) :: V, a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_cons.1 ha).elim (fun e => e ▸ hN) (hV a)
  have wcap : ∀ a ∈ [(N, true), (N, false)], a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hN
  have wmid : ∀ a ∈ [(N, true)] ++ ((N, false) :: V), a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (wt a) (wNV a)
  have cap : IsRealisableMap X [(N, true), (N, false)] []
      (fun o i => if o = [] ∧ i.drop 1 = (i.take 1).reverse then 1 else 0) :=
    Or.inl (RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection [(N, false)] (mem_railLetters wf))
  have P1 := IsRealisableMap.parallel wt wt hU wNV (isRealisableMap_identity [(N, true)] wt) h
  have P2 := IsRealisableMap.parallel wcap (by simp) hV hV cap (isRealisableMap_identity V hV)
  have S := IsRealisableMap.series wmid P1 P2
  refine S.congr_valid fun o i vo vi => ?_
  obtain ⟨n, u, rfl, hn⟩ : ∃ n u, i = n :: u ∧ n < (𝕋).alphabet.dim N := by
    rcases vi with _ | ⟨hn, _⟩
    exact ⟨_, _, rfl, hn⟩
  show ∑ c : Fin ((𝕋).alphabet.dim N), ∑ d : Fin ((𝕋).alphabet.dim N), sumOver (𝕋).alphabet.dim V (fun z =>
      (if ([] : List ℕ) = [] ∧ [d.val] = [c.val] then 1 else 0) * (if o = z then 1 else 0) *
        ((if [c.val] = [n] then 1 else 0) * β (d.val :: z) u)) = β (n :: o) u
  have step : ∀ c d : Fin ((𝕋).alphabet.dim N), sumOver (𝕋).alphabet.dim V (fun z =>
      (if ([] : List ℕ) = [] ∧ [d.val] = [c.val] then 1 else 0) * (if o = z then 1 else 0) *
        ((if [c.val] = [n] then 1 else 0) * β (d.val :: z) u)) =
      (if d.val = c.val then 1 else 0) * ((if c.val = n then 1 else 0) * β (d.val :: o) u) := by
    intro c d
    rw [← MagicBlocks.sumOver_delta (𝕋).alphabet.dim V o vo (fun z =>
      (if d.val = c.val then 1 else 0) * ((if c.val = n then 1 else 0) * β (d.val :: z) u))]
    refine sumOver_congr _ _ fun z _ => ?_
    simp only [true_and, List.cons.injEq, and_true]
    ring
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => step c d]
  rw [Finset.sum_congr rfl fun c _ => sum_delta_head c.isLt (fun d => (if c.val = n then 1 else 0) * β (d :: o) u)]
  exact sum_delta_head hn (fun c => β (c :: o) u)

/-- **The input current at the end of a realisable map bends to the end of its output**: for a realisable map
`β : U M → V`, the map `U → V M^∨` reading `β(v; u m)` at `(v m; u)`, the series of the cup of `M` with `β ⊗ 1`, is
realisable. -/
theorem IsRealisableMap.bendInLast {U V : Word} {M : ℕ} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (hM : M ∈ (𝕋).oldLetters)
    {β : List ℕ → List ℕ → (routeLetters X).K.K} (h : IsRealisableMap X (U ++ [(M, false)]) V β) :
    IsRealisableMap X U (V ++ [(M, true)]) fun o i => β (o.take V.length) (i ++ o.drop V.length) := by
  have wt : ∀ a ∈ [(M, true)], a.1 ∈ (𝕋).oldLetters := by simpa using hM
  have wf : ∀ a ∈ [(M, false)], a.1 ∈ (𝕋).oldLetters := by simpa using hM
  have wcup : ∀ a ∈ [(M, false), (M, true)], a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hM
  have wUM : ∀ a ∈ U ++ [(M, false)], a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (hU a) (wf a)
  have wmid : ∀ a ∈ U ++ [(M, false), (M, true)], a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (hU a) (wcup a)
  have cup : IsRealisableMap X [] [(M, false), (M, true)]
      (fun o i => if i = [] ∧ o.drop 1 = (o.take 1).reverse then 1 else 0) :=
    Or.inl (RangeMap.cup (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection [(M, false)] (mem_railLetters wf))
  have Q1 := IsRealisableMap.parallel hU hU (by simp) wcup (isRealisableMap_identity U hU) cup
  have Q2 := IsRealisableMap.parallel wUM hV wt wt h (isRealisableMap_identity [(M, true)] wt)
  rw [List.append_assoc] at Q2
  have S := IsRealisableMap.series wmid Q1 Q2
  rw [List.append_nil] at S
  refine S.congr_valid fun o i vo vi => ?_
  have li : i.length = U.length := valid_length vi
  obtain ⟨m, hmo, hm⟩ : ∃ m, o.drop V.length = [m] ∧ m < (𝕋).alphabet.dim M := by
    have v := vo.drop_append
    generalize o.drop V.length = l at v
    rcases v with _ | ⟨hm, v⟩
    cases v
    exact ⟨_, rfl, hm⟩
  show sumOver (𝕋).alphabet.dim (U ++ [(M, false), (M, true)]) (fun k =>
      β (o.take V.length) (k.take (U ++ [(M, false)]).length) *
        (if o.drop V.length = k.drop (U ++ [(M, false)]).length then 1 else 0) *
      ((if k.take U.length = i.take U.length then 1 else 0) *
        (if i.drop U.length = [] ∧ (k.drop U.length).drop 1 = ((k.drop U.length).take 1).reverse then 1 else 0))) =
    β (o.take V.length) (i ++ o.drop V.length)
  rw [sumOver_append_word, hmo]
  rw [← MagicBlocks.sumOver_delta (𝕋).alphabet.dim U i vi (fun u => β (o.take V.length) (u ++ [m]))]
  refine sumOver_congr _ _ fun u vu => ?_
  have lu : u.length = U.length := valid_length vu
  show ∑ c : Fin ((𝕋).alphabet.dim M), ∑ d : Fin ((𝕋).alphabet.dim M),
      β (o.take V.length) ((u ++ [c.val, d.val]).take (U ++ [(M, false)]).length) *
        (if [m] = (u ++ [c.val, d.val]).drop (U ++ [(M, false)]).length then 1 else 0) *
      ((if (u ++ [c.val, d.val]).take U.length = i.take U.length then 1 else 0) *
        (if i.drop U.length = [] ∧ ((u ++ [c.val, d.val]).drop U.length).drop 1 =
          (((u ++ [c.val, d.val]).drop U.length).take 1).reverse then 1 else 0)) = _
  have e₁ : ∀ c d : ℕ, (u ++ [c, d]).take (U ++ [(M, false)]).length = u ++ [c] := by
    intro c d
    rw [List.length_append, ← lu, List.take_append, List.take_of_length_le (by simp)]
    simp
  have e₂ : ∀ c d : ℕ, (u ++ [c, d]).drop (U ++ [(M, false)]).length = [d] := by
    intro c d
    rw [List.length_append, ← lu, List.drop_append, List.drop_of_length_le (by simp)]
    simp
  have e₃ : ∀ c d : ℕ, (u ++ [c, d]).take U.length = u := fun c d => by rw [← lu]; exact List.take_left' rfl
  have e₄ : ∀ c d : ℕ, (u ++ [c, d]).drop U.length = [c, d] := fun c d => by rw [← lu]; exact List.drop_left' rfl
  have e₅ : i.take U.length = i := by rw [← li]; exact List.take_length
  have e₆ : i.drop U.length = [] := by rw [← li]; exact List.drop_length
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, true_and, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.reverse_singleton, List.cons.injEq, and_true]
  have step : ∀ c d : Fin ((𝕋).alphabet.dim M),
      β (o.take V.length) (u ++ [c.val]) * (if m = d.val then 1 else 0) * ((if u = i then 1 else 0) *
        (if d.val = c.val then 1 else 0)) =
      (if d.val = c.val then 1 else 0) * ((if c.val = m then 1 else 0) * ((if i = u then 1 else 0) *
        β (o.take V.length) (u ++ [c.val]))) := by
    intro c d
    by_cases h₁ : d.val = c.val
    · rw [h₁]
      by_cases h₂ : c.val = m
      · subst h₂
        by_cases h₃ : u = i
        · subst h₃; simp
        · simp [h₃, Ne.symm h₃]
      · simp [h₂, Ne.symm h₂]
    · simp [h₁]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => step c d]
  rw [Finset.sum_congr rfl fun c _ => sum_delta_head c.isLt (fun d => (if c.val = m then 1 else 0) *
    ((if i = u then 1 else 0) * β (o.take V.length) (u ++ [c.val])))]
  rw [sum_delta_head hm (fun c => (if i = u then 1 else 0) * β (o.take V.length) (u ++ [c]))]

/-- **The bent transport of a factor is realisable**: the transport `τ` carrying the vacuum of a factor
across a string of wires, the transport of its current through the string with the current legs bent
(`FoldedExtraction.tauG`), is a realisable map from `N'^∨ Y` to `Y N^∨`, `N'` the transported current. -/
theorem isRealisableMap_tauG {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    IsRealisableMap X ([((routeExtraction X).transported Y ((routeExtraction X).vacLetter ω), true)] ++ Y)
      (Y ++ [((routeExtraction X).vacLetter ω, true)]) ((routeExtraction X).tauG Y (some ω)) := by
  have hM : (routeExtraction X).vacLetter ω ∈ (𝕋).oldLetters := (routeExtraction X).letterOld s ω hω
  by_cases hY0 : Y = []
  · subst hY0
    refine (isRealisableMap_identity [((routeExtraction X).vacLetter ω, true)] (by simpa using hM)).congr_valid
      fun o i _ _ => ?_
    simp [ReplayTable.FoldedExtraction.tauG]
  · have hN : trW (routeLetters X).letterTr Y ((routeExtraction X).vacLetter ω) ∈ (𝕋).oldLetters :=
      TransportLabel.trW_mem (routeLetters X).letterTr {x | x ∈ (routeLetters X).oldLetters}
        (fun y M hM => (routeLetters X).letterTr_oldLetters y M hM) Y _ hM
    have wYM : ∀ a ∈ Y ++ [((routeExtraction X).vacLetter ω, false)], a.1 ∈ (𝕋).oldLetters := fun a ha =>
      (List.mem_append.1 ha).elim (hY a) (by simpa using fun e : a = _ => e ▸ hM)
    have wNY : ∀ a ∈ (trW (routeLetters X).letterTr Y ((routeExtraction X).vacLetter ω), true) :: Y,
        a.1 ∈ (𝕋).oldLetters := fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ hN) (hY a)
    have B := isRealisableMap_transportCoupon Y _ hY hM
    have B1 := IsRealisableMap.bendOutHead wYM hY hN B
    have B2 := IsRealisableMap.bendInLast (U := (trW (routeLetters X).letterTr Y
      ((routeExtraction X).vacLetter ω), true) :: Y) wNY hY hM B1
    refine B2.congr_valid fun o i _ vi => ?_
    obtain ⟨n, i', rfl⟩ : ∃ n i', i = n :: i' := by
      rcases vi with _ | ⟨_, _⟩
      exact ⟨_, _, rfl⟩
    simp only [ReplayTable.FoldedExtraction.tauG, hY0, ↓reduceIte, List.cons_append, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append]
    rfl

end Route

end SymPlGH.Paper.Section14RecordKit
