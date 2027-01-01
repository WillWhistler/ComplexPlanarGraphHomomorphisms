module

public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Paper.Section14RecordFormsNodes

/-!
# The maps of the system at the matrix of the datum are closed under the operations of the form rules

The maps of the wire system of Lemma 14.13 at the matrix of the datum, read at the kit (`genMap`), are the complex
multiples of the realisable maps of the table between the expansions that commute with the passages of both
colours. This file proves that they form a class closed under the operations of the form rules (`MapClosure`):

* on the table: the maps of the system compose in series and in parallel and contain the identities
  (`isSystemMap_series`, `isSystemMap_parallel`, `isSystemMap_identity`); closing an output string `Y Y^∨` by the
  pairing is the series with `1 ⊗ cap ⊗ 1` (`IsRealisableMap.closeOut`, `isSystemMap_close`), and inserting the cup
  of a string into the output is the series with `1 ⊗ cup ⊗ 1` (`cupLayer`, `isSystemMap_cup`);
* at the kit: the expansions carry each operation to the same operation on the table (`genMap_comp`,
  `genMap_tensor`, `genMap_ident`, `genMap_smul`, `genMap_close`, `genMap_cup`), so the maps of the system are a
  class closed under the operations (`genMap_mapClosure`, `routeGen_mapClosure`).

Lemma 14.13 (Step 7), proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record (NVal MapClosure identVal)
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

/-! ## The cup layer -/

/-- **The cup layer summed against a map**: the identities on both sides of the inserted cup read the two parts of
the index list. -/
theorem cupLayer {K : Type} [CommRing K] (dim : ℕ → ℕ) {Y₁ Y₂ : Word} (c : K) (H : List ℕ → K) {a b : List ℕ}
    (va : Valid dim Y₁ a) (vb : Valid dim Y₂ b) :
    sumOver dim (Y₁ ++ Y₂) (fun m => ((if a = m.take Y₁.length then (1 : K) else 0) *
      (c * (if b = m.drop Y₁.length then (1 : K) else 0))) * H m) = c * H (a ++ b) := by
  rw [sumOver_append_words]
  have e : ∀ l, Valid dim Y₁ l → sumOver dim Y₂ (fun r => ((if a = (l ++ r).take Y₁.length then (1 : K) else 0) *
      (c * (if b = (l ++ r).drop Y₁.length then (1 : K) else 0))) * H (l ++ r)) =
      (if a = l then (1 : K) else 0) * (c * H (l ++ b)) := by
    intro l vl
    have ll : l.length = Y₁.length := valid_length vl
    have e2 : ∀ r, ((if a = (l ++ r).take Y₁.length then (1 : K) else 0) *
        (c * (if b = (l ++ r).drop Y₁.length then (1 : K) else 0))) * H (l ++ r) =
        (if b = r then (1 : K) else 0) * ((if a = l then (1 : K) else 0) * (c * H (l ++ r))) := by
      intro r
      rw [← ll, List.take_left, List.drop_left]
      ring
    exact (sumOver_congr dim Y₂ fun r _ => e2 r).trans
      (MagicBlocks.sumOver_delta dim Y₂ b vb fun r => (if a = l then (1 : K) else 0) * (c * H (l ++ r)))
  exact (sumOver_congr dim Y₁ e).trans (MagicBlocks.sumOver_delta dim Y₁ a va fun l => c * H (l ++ b))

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

/-! ## The maps of the system on the table -/

/-- A map of the system agrees with every map agreeing with it on the valid index lists. -/
theorem isSystemMap_congr {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters) (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters)
    {M M' : List ℕ → List ℕ → (routeLetters X).K.K} (h : IsSystemMap X U V M)
    (e : ∀ o i, Valid (𝕋).old.dim V o → Valid (𝕋).old.dim U i → M o i = M' o i) : IsSystemMap X U V M' :=
  ⟨h.1.congr_valid fun o i vo vi => e o i ((𝕋).valid_old_dim hV vo) ((𝕋).valid_old_dim hU vi),
    fun s => IsNaturalMap.congr_valid e (h.2 s)⟩

/-- **The maps of the system compose in series.** -/
theorem isSystemMap_series {U V W : Word} (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters)
    {M N : List ℕ → List ℕ → (routeLetters X).K.K} (hM : IsSystemMap X U V M) (hN : IsSystemMap X V W N) :
    IsSystemMap X U W fun o i => sumOver (𝕋).old.dim V fun m => N o m * M m i :=
  ⟨(IsRealisableMap.series hV hM.1 hN.1).congr_valid fun _ _ _ _ => (𝕋).sumOver_old_dim V hV _,
    fun s => isNaturalMap_comp (hM.2 s) (hN.2 s)⟩

/-- **The maps of the system compose in parallel.** -/
theorem isSystemMap_parallel {U V U' V' : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (hV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) (hU' : ∀ a ∈ U', a.1 ∈ (𝕋).oldLetters)
    (hV' : ∀ a ∈ V', a.1 ∈ (𝕋).oldLetters) {M M' : List ℕ → List ℕ → (routeLetters X).K.K}
    (hM : IsSystemMap X U V M) (hM' : IsSystemMap X U' V' M') :
    IsSystemMap X (U ++ U') (V ++ V')
      fun o i => M (o.take V.length) (i.take U.length) * M' (o.drop V.length) (i.drop U.length) :=
  ⟨IsRealisableMap.parallel hU hV hU' hV' hM.1 hM'.1, fun s => isNaturalMap_tensor (hM.2 s) (hM'.2 s)⟩

/-- **The identity of a string of wires is a map of the system.** -/
theorem isSystemMap_identity (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    IsSystemMap X Y Y fun o i => if o = i then 1 else 0 :=
  ⟨isRealisableMap_identity Y hY, fun _ => isNaturalMap_identity Y⟩

/-- **A realisable map closed against the pairing is realisable**: for a realisable map `M : U → Y₁ Y Y^∨ Y₂`, the
map `U → Y₁ Y₂` pairing `Y` with `Y^∨` is the series of `M` with `1 ⊗ cap ⊗ 1`. -/
theorem IsRealisableMap.closeOut {U Y₁ Y Y₂ : Word} (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters)
    (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters)
    {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X U (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) M) :
    IsRealisableMap X U (Y₁ ++ Y₂) fun o i =>
      sumOver (𝕋).old.dim Y (fun x => M (o.take Y₁.length ++ ((x ++ x.reverse) ++ o.drop Y₁.length)) i) := by
  rcases h with h | h
  · set P := WordNode.dualWord Y with hP
    have hdP : WordNode.dualWord P = Y := dualWord_dualWord Y
    have oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters := dualWord_wires hY
    have oldDP : ∀ a ∈ WordNode.dualWord P ++ P, a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact dualWord_wires oldP a h'
      · exact oldP a h'
    have oldMid : ∀ a ∈ Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂), a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      rcases List.mem_append.mp h' with h'' | h''
      · exact oldDP a h''
      · exact h₂ a h''
    have cap := RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection P (mem_railLetters oldP)
    have id₁ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₁ (mem_railLetters h₁)
    have id₂ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₂ (mem_railLetters h₂)
    have g := RangeMap.parallel (routeRailCoords X).currentLength (mem_railLetters h₁) (mem_railLetters h₁)
      (mem_railLetters (fun a ha => by
        rcases List.mem_append.mp ha with h' | h'
        · exact oldDP a h'
        · exact h₂ a h'))
      (mem_railLetters (fun a ha => by simpa using h₂ a (by simpa using ha))) id₁
      (RangeMap.parallel (routeRailCoords X).currentLength (mem_railLetters oldDP) (by simp) (mem_railLetters h₂)
        (mem_railLetters h₂) cap id₂)
    have h' : RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
        (tableRailEmbed (𝕋).L (routeLetters X).embed)
        (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
        (𝕋).alphabet.dim U (Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂)) M := by
      rw [hdP]; exact h
    have c := RangeMap.series (routeRailCoords X).iso (mem_railLetters oldMid) h' g
    simp only [List.nil_append] at c
    refine Or.inl (c.congr_valid fun o i vo _ => ?_)
    have e := capAt_layer (A := ⟨(𝕋).alphabet.dim, fun _ _ _ _ _ => 0⟩) (L := Y₁) (P := P) (R := Y₂)
      (fun m => M m i) o vo
    simp only [List.length_nil, List.take_zero, List.drop_zero, true_and] at e ⊢
    rw [e, hdP, (𝕋).sumOver_old_dim Y hY]
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ Y _ = 0
    have vo' : Valid (𝕋).old.dim (Y₁ ++ Y₂) o := (𝕋).valid_old_dim (by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      · exact h₂ a h') vo
    rw [sumOver_congr _ Y fun x vx => h _ i ((𝕋).valid_alphabet_of_old (by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      rcases List.mem_append.mp h' with h'' | h''
      · rcases List.mem_append.mp h'' with h3 | h3
        · exact hY a h3
        · exact dualWord_wires hY a h3
      · exact h₂ a h'') (valid_close vo' vx)) vi]
    exact sumOver_zeros _ Y

/-- **Closing an output string of a map of the system by the pairing** gives a map of the system (the map form of
closing a box, Lemma 14.13). -/
theorem isSystemMap_close {U Y₁ Y Y₂ : Word} (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters)
    (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters)
    {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsSystemMap X U (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) M) :
    IsSystemMap X U (Y₁ ++ Y₂) fun o i =>
      sumOver (𝕋).old.dim Y (fun x => M (o.take Y₁.length ++ ((x ++ x.reverse) ++ o.drop Y₁.length)) i) :=
  ⟨IsRealisableMap.closeOut h₁ hY h₂ h.1,
    fun s => isNaturalMap_close ((𝕋).magic s) ((𝕋).mate s) U Y₁ Y Y₂ hY M (h.2 s)⟩

/-- **Inserting the cup of a string into the output of a map of the system** gives a map of the system: the series
of the map with `1 ⊗ cup ⊗ 1`. -/
theorem isSystemMap_cup {U Y₁ Y Y₂ : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters) (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters)
    (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters)
    {M : List ℕ → List ℕ → (routeLetters X).K.K} (h : IsSystemMap X U (Y₁ ++ Y₂) M) :
    IsSystemMap X U (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) fun o i =>
      (if ((o.drop Y₁.length).take (Y ++ WordNode.dualWord Y).length).drop Y.length =
          (((o.drop Y₁.length).take (Y ++ WordNode.dualWord Y).length).take Y.length).reverse then 1 else 0) *
        M (o.take Y₁.length ++ (o.drop Y₁.length).drop (Y ++ WordNode.dualWord Y).length) i := by
  have hYd : ∀ a ∈ Y ++ WordNode.dualWord Y, a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (hY a) (dualWord_wires hY a)
  have hYd₂ : ∀ a ∈ (Y ++ WordNode.dualWord Y) ++ Y₂, a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (hYd a) (h₂ a)
  have h₁₂ : ∀ a ∈ Y₁ ++ Y₂, a.1 ∈ (𝕋).oldLetters := fun a ha => (List.mem_append.1 ha).elim (h₁ a) (h₂ a)
  have hout : ∀ a ∈ Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂), a.1 ∈ (𝕋).oldLetters := fun a ha =>
    (List.mem_append.1 ha).elim (h₁ a) (hYd₂ a)
  have cupR : IsRealisableMap X [] (Y ++ WordNode.dualWord Y)
      (fun o i => if i = [] ∧ o.drop Y.length = (o.take Y.length).reverse then 1 else 0) :=
    Or.inl (RangeMap.cup (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y (mem_railLetters hY))
  have cupN : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) [] (Y ++ WordNode.dualWord Y)
      (fun o i => if i = [] ∧ o.drop Y.length = (o.take Y.length).reverse then (1 : (routeLetters X).K.K) else 0) :=
    fun s => isNaturalMap_ofState (IsNaturalState.congr_valid (fun y _ => by simp)
      (isNaturalState_cup ((𝕋).magic s) Y hY fun x hx => (𝕋).mate s x (hY x hx)))
  have G : IsSystemMap X (Y₁ ++ ([] ++ Y₂)) (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) _ :=
    isSystemMap_parallel h₁ h₁ (by simpa using h₂) hYd₂ (isSystemMap_identity Y₁ h₁)
      (isSystemMap_parallel (by simp) hYd h₂ h₂ ⟨cupR, cupN⟩ (isSystemMap_identity Y₂ h₂))
  have S := isSystemMap_series h₁₂ h G
  refine isSystemMap_congr hU hout S fun o i vo _ => ?_
  simp only [List.length_nil, List.take_zero, List.drop_zero, true_and]
  exact cupLayer (𝕋).old.dim _ (fun m => M m i) vo.take_append vo.drop_append.drop_append

/-! ## The maps of the system at the kit -/

variable (B : KitBlocks X)

/-- The expansion of an index list of `U V` splits at the expansion of `U`. -/
theorem expandI_split {U V : Word} {A : List ℕ} (h : Valid (kit B).dim (U ++ V) A) :
    (expandI (routeLetters X).dim B.wl (U ++ V) A).take (expandW B.wl U).length =
        expandI (routeLetters X).dim B.wl U (A.take U.length) ∧
      (expandI (routeLetters X).dim B.wl (U ++ V) A).drop (expandW B.wl U).length =
        expandI (routeLetters X).dim B.wl V (A.drop U.length) := by
  have l := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) h.take_append
  rw [expandI_append_valid h]
  exact ⟨List.take_left' l, List.drop_left' l⟩

variable {B}

/-- A map of the system agrees with every map agreeing with it on the valid index lists. -/
theorem genMap_congr {U V : Word} {J J' : List ℕ → List ℕ → ℂ}
    (e : ∀ y x, Valid (kit B).dim V y → Valid (kit B).dim U x → J y x = J' y x) (h : genMap B U V J) :
    genMap B U V J' := by
  obtain ⟨a, M, hM, eJ⟩ := h
  exact ⟨a, M, hM, fun y x vy vx => (e y x vy vx).symm.trans (eJ y x vy vx)⟩

/-- **The maps of the system compose in series** at the kit. -/
theorem genMap_comp {U V W : Word} {J K : List ℕ → List ℕ → ℂ} (hJ : genMap B U V J) (hK : genMap B V W K) :
    genMap B U W fun o i => sumOver (kit B).dim V fun m => K o m * J m i := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  obtain ⟨b, N, hN, eK⟩ := hK
  refine ⟨b * a, _, isSystemMap_series (expandW_old B V) hM hN, fun y x vy vx => ?_⟩
  beta_reduce
  rw [sumOver_congr (kit B).dim V fun m vm => by rw [eK y m vy vm, eJ m x vm vx], map_sumOver]
  rw [← sumOver_mul_left]
  refine (sumOver_congr _ V fun m _ => ?_).trans
    (sumOver_whole (M := ℂ) (dimE := (routeLetters X).dim) (wl := B.wl) V _)
  rw [map_mul]; ring

/-- **The maps of the system compose in parallel** at the kit. -/
theorem genMap_tensor {U V U' V' : Word} {J J' : List ℕ → List ℕ → ℂ} (hJ : genMap B U V J)
    (hJ' : genMap B U' V' J') :
    genMap B (U ++ U') (V ++ V')
      fun o i => J (o.take V.length) (i.take U.length) * J' (o.drop V.length) (i.drop U.length) := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  obtain ⟨b, N, hN, eJ'⟩ := hJ'
  have P := isSystemMap_parallel (expandW_old B U) (expandW_old B V) (expandW_old B U') (expandW_old B V') hM hN
  refine ⟨a * b, _, by rw [expandW_append, expandW_append]; exact P, fun y x vy vx => ?_⟩
  beta_reduce
  obtain ⟨ty, dy⟩ := expandI_split B vy
  obtain ⟨tx, dx⟩ := expandI_split B vx
  rw [eJ _ _ vy.take_append vx.take_append, eJ' _ _ vy.drop_append vx.drop_append, ty, dy, tx, dx, map_mul]
  ring

/-- **The identities are maps of the system** at the kit. -/
theorem genMap_ident (W : Word) : genMap B W W fun o i => if o = i then 1 else 0 := by
  refine ⟨1, _, isSystemMap_identity (expandW B.wl W) (expandW_old B W), fun y x vy vx => ?_⟩
  beta_reduce
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h, if_neg (fun e => h (expandI_injective vy vx e)), map_zero, mul_zero]

/-- **The multiples of a map of the system are maps of the system** at the kit. -/
theorem genMap_smul (c : ℂ) {U V : Word} {J : List ℕ → List ℕ → ℂ} (hJ : genMap B U V J) :
    genMap B U V fun o i => c * J o i := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  exact ⟨c * a, M, hM, fun y x vy vx => by show c * J y x = _; rw [eJ y x vy vx]; ring⟩

/-- **Closing an output string of a map of the system by the pairing** gives a map of the system at the kit. -/
theorem genMap_close {U Y₁ Y Y₂ : Word} {J : List ℕ → List ℕ → ℂ}
    (hJ : genMap B U (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) J) :
    genMap B U (Y₁ ++ Y₂) fun o i =>
      sumOver (kit B).dim Y fun u => J (o.take Y₁.length ++ ((u ++ u.reverse) ++ o.drop Y₁.length)) i := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  have eW : expandW B.wl (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) =
      expandW B.wl Y₁ ++ ((expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y)) ++ expandW B.wl Y₂) := by
    simp only [expandW_append, expandW_dualWord]
  refine ⟨a, fun o i => sumOver (𝕋).old.dim (expandW B.wl Y) (fun x =>
      M (o.take (expandW B.wl Y₁).length ++ ((x ++ x.reverse) ++ o.drop (expandW B.wl Y₁).length)) i), ?_,
    fun y x vy vx => ?_⟩
  · rw [expandW_append]
    exact isSystemMap_close (expandW_old B Y₁) (expandW_old B Y) (expandW_old B Y₂) (eW ▸ hM)
  · beta_reduce
    obtain ⟨ty, dy⟩ := expandI_split B vy
    rw [ty, dy, map_sumOver]
    have v₁ := vy.take_append
    have v₂ := vy.drop_append
    have term : ∀ u, Valid (kit B).dim Y u →
        J (y.take Y₁.length ++ ((u ++ u.reverse) ++ y.drop Y₁.length)) x =
          a * (fun z => (routeLetters X).K.complexEmbedding
            (M (expandI (routeLetters X).dim B.wl Y₁ (y.take Y₁.length) ++
              ((z ++ z.reverse) ++ expandI (routeLetters X).dim B.wl Y₂ (y.drop Y₁.length)))
              (expandI (routeLetters X).dim B.wl U x))) (expandI (routeLetters X).dim B.wl Y u) := by
      intro u vu
      rw [eJ _ x (valid_close vy vu) vx]
      have lu : u.length = Y.length := valid_length vu
      have lt : (y.take Y₁.length).length = Y₁.length := valid_length v₁
      rw [expandI_append _ _ _ _ lt, expandI_append _ _ _ _ (by simp [lu, SymPlGH.Record.Direct.length_dualWord]),
        expandI_append _ _ _ _ lu, expandI_dualWord Y u lu]
    rw [sumOver_congr (kit B).dim Y term, sumOver_mul_left]
    congr 1
    exact sumOver_whole (M := ℂ) (dimE := (routeLetters X).dim) (wl := B.wl) Y (fun z =>
      (routeLetters X).K.complexEmbedding (M (expandI (routeLetters X).dim B.wl Y₁ (y.take Y₁.length) ++
        ((z ++ z.reverse) ++ expandI (routeLetters X).dim B.wl Y₂ (y.drop Y₁.length))) (expandI (routeLetters X).dim B.wl U x)))

/-- **Inserting the cup of a string into the output of a map of the system** gives a map of the system at the
kit. -/
theorem genMap_cup {U Y₁ Y Y₂ : Word} {J : List ℕ → List ℕ → ℂ} (hJ : genMap B U (Y₁ ++ Y₂) J) :
    genMap B U (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) fun o i =>
      (if ((o.drop Y₁.length).take (Y ++ WordNode.dualWord Y).length).drop Y.length =
          (((o.drop Y₁.length).take (Y ++ WordNode.dualWord Y).length).take Y.length).reverse then 1 else 0) *
        J (o.take Y₁.length ++ o.drop (Y₁.length + (Y ++ WordNode.dualWord Y).length)) i := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  refine ⟨a, fun o i =>
      (if ((o.drop (expandW B.wl Y₁).length).take (expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y)).length).drop
          (expandW B.wl Y).length =
          (((o.drop (expandW B.wl Y₁).length).take
            (expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y)).length).take (expandW B.wl Y).length).reverse
        then 1 else 0) *
        M (o.take (expandW B.wl Y₁).length ++
          (o.drop (expandW B.wl Y₁).length).drop (expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y)).length) i,
    ?_, fun y x vy vx => ?_⟩
  · simp only [expandW_append, expandW_dualWord]
    exact isSystemMap_cup (expandW_old B U) (expandW_old B Y₁) (expandW_old B Y) (expandW_old B Y₂)
      (by rw [← expandW_append]; exact hM)
  · beta_reduce
    obtain ⟨ty, dy⟩ := expandI_split B vy
    have vt := vy.take_append
    have vw := vy.drop_append
    obtain ⟨tw, dw⟩ := expandI_split B vw
    have vp := vw.take_append
    have vd := vw.drop_append
    obtain ⟨tp, dp⟩ := expandI_split B vp
    have vu := vp.take_append
    have vv := vp.drop_append
    have eYd : expandW B.wl (Y ++ WordNode.dualWord Y) = expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y) := by
      rw [expandW_append, expandW_dualWord]
    rw [eYd] at tw dw
    rw [ty, dy, tw, dw, tp, dp]
    set w := y.drop Y₁.length
    set p := w.take (Y ++ WordNode.dualWord Y).length
    have hd : y.drop (Y₁.length + (Y ++ WordNode.dualWord Y).length) = w.drop (Y ++ WordNode.dualWord Y).length := by
      rw [List.drop_drop]
    have lt : (y.take Y₁.length).length = Y₁.length := valid_length vt
    rw [hd, eJ _ x (List.rel_append vt vd) vx, expandI_append _ _ _ _ lt]
    have hl : (p.take Y.length).length = Y.length := valid_length vu
    have iff : p.drop Y.length = (p.take Y.length).reverse ↔
        expandI (routeLetters X).dim B.wl (WordNode.dualWord Y) (p.drop Y.length) =
          (expandI (routeLetters X).dim B.wl Y (p.take Y.length)).reverse := by
      rw [← expandI_dualWord Y _ hl]
      constructor
      · intro e; rw [e]
      · intro e
        exact expandI_injective vv (valid_dualWord_reverse vu) e
    by_cases hc : p.drop Y.length = (p.take Y.length).reverse
    · rw [if_pos hc, if_pos (iff.1 hc), one_mul, one_mul]
    · rw [if_neg hc, if_neg (fun e => hc (iff.2 e)), zero_mul, zero_mul, map_zero, mul_zero]

/-! ## The class of the maps of the system -/

variable (B) in
/-- **The maps of the system are closed under the operations of the form rules** (Lemma 14.13, Step 7, read at the
kit; proof of Lemma 14.23, `Boxes`): series, parallel, the identities, multiples, closing an output string by the
pairing, inserting a cup, and agreement at the valid index lists. -/
theorem genMap_mapClosure (letters : List ℕ) :
    MapClosure (kit B).dim letters fun A => genMap B A.src A.tgt A.f where
  congr {A₁ A₂} hs ht e g := by
    obtain ⟨s₁, t₁, f₁⟩ := A₁
    obtain ⟨s₂, t₂, f₂⟩ := A₂
    simp only at hs ht e g ⊢
    subst hs ht
    exact genMap_congr e g
  comp {A₁ A₂} h g₁ g₂ := by
    obtain ⟨s₁, t₁, f₁⟩ := A₁
    obtain ⟨s₂, t₂, f₂⟩ := A₂
    simp only at h g₁ g₂
    subst h
    exact genMap_congr (fun y x _ _ => (if_pos rfl).symm) (genMap_comp g₁ g₂)
  tensor g₁ g₂ := genMap_tensor g₁ g₂
  ident W _ := genMap_ident W
  smul c _ g := genMap_smul c g
  close {A Y₁ Y Y₂} _ h g := by
    obtain ⟨s, t, f⟩ := A
    simp only at h g ⊢
    subst h
    have et : (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).take Y₁.length = Y₁ := List.take_left
    have ed : (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).drop (Y₁.length + 2 * Y.length) = Y₂ := by
      rw [(List.append_assoc Y₁ (Y ++ WordNode.dualWord Y) Y₂).symm,
        show Y₁.length + 2 * Y.length = (Y₁ ++ (Y ++ WordNode.dualWord Y)).length by
          simp [SymPlGH.Record.Direct.length_dualWord]; ring, List.drop_left]
    have eY : ((Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).drop Y₁.length).take Y.length = Y := by
      rw [List.drop_left, List.append_assoc, List.take_left]
    show genMap B s ((Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).take Y₁.length ++
      (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).drop (Y₁.length + 2 * Y.length)) _
    rw [et, ed]
    refine genMap_congr (fun y x _ _ => ?_) (genMap_close g)
    show _ = sumOver (kit B).dim (((Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)).drop Y₁.length).take Y.length) _
    rw [eY]
    simp only [List.append_assoc]
  cup {A Y₁ Y₂ Y} _ h g := by
    obtain ⟨s, t, f⟩ := A
    simp only at h g ⊢
    subst h
    have et : (Y₁ ++ Y₂).take Y₁.length ++ (Y ++ WordNode.dualWord Y) ++ (Y₁ ++ Y₂).drop Y₁.length =
        Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂) := by
      rw [List.take_left, List.drop_left, List.append_assoc]
    show genMap B s ((Y₁ ++ Y₂).take Y₁.length ++ (Y ++ WordNode.dualWord Y) ++ (Y₁ ++ Y₂).drop Y₁.length) _
    rw [et]
    refine genMap_congr (fun y x _ _ => ?_) (genMap_cup g)
    simp [NVal.insertOut, NVal.cupOf]

end Route

/-- **The maps of the system at the matrix of the datum are closed under the operations of the form rules**
(Lemma 14.13, Step 7; proof of Lemma 14.23, `Boxes`). -/
theorem routeGen_mapClosure {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
    {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
        D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
    (letters : List ℕ) :
    MapClosure (kit (routeBlocks X)).dim letters fun A => genMap (routeBlocks X) A.src A.tgt A.f :=
  genMap_mapClosure (routeBlocks X) letters

end SymPlGH.Paper.Section14RecordKit
