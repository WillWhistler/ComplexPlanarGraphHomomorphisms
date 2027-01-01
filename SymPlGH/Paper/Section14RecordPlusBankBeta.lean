module

public import SymPlGH.Paper.Section14RecordPlusBankBetaRange
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# The inverse map `β` of a bank wire through the crossings of the colour (Section 14.10)

The inverse map `β` of a string `Y` past a bank wire of the dual current `N^∨`, from `N^∨ Y` to `Y M^∨` (`N` the
current `M` transported past `Y`), is written with the inclusions of the bank wires into the matrices `[A^∨, A]` of the
colour wire `A` of their side and the crossings of the colour (`PlusCatalogue.betaInvRV`): the inclusion of `N^∨`, the
colour `A` passing `Y` from its left (`crossRight1V`), the dual colour `A^∨` passing `Y` from its left as the crossing
of `A` from the right with its two legs bent (`crossDualV`), and the adjoint of the inclusion of `M^∨`. At the bank
wires of the route this is the transport `transV Y M : Y M → N Y` with its two current legs bent
(`betaInvRV_eqOn_bend`): the entries of the inclusions are the coordinates of the currents in their charts
(`closure_coord`), and the cable of the colour carries the coordinates of `M` to those of `N` against the transport
(`cableW_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.Decision.Even.Exist
open scoped BigOperators

/-! ## The map -/

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ)

/-- **The dual colour of a side passing a string from its left**, `A^∨ Y → Y A^∨`: the crossing of the colour from
the right, `Y A → A Y`, with its two colour legs bent. -/
def PlusCatalogue.crossDualV (s : Bool) (Y : Word) : NVal :=
  currentBendV dimE (Cat.crossLeftV dimE s false [Y]) Y (Cat.colour s).1 (Cat.colour s).1

/-- **The inverse map `β` of a string `Y` past the wire `m`**, `m Y → Y nn`, through the crossings of the colour of
the side of `m`: the inclusion of `m` into the matrices `[A^∨, A]`, the colour `A` passing `Y` from its left, the dual
colour `A^∨` passing `Y` from its left, and the adjoint of the inclusion of `nn`. -/
def PlusCatalogue.betaInvRV (Y : Word) (m nn : Letter) : NVal :=
  NVal.comp dimE (NVal.tensor (optVal (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) (NVal.idOn Y))
    (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter (Cat.side m) true])
        (Cat.crossRight1V dimE (Cat.side m) false Y))
      (NVal.comp dimE (NVal.tensor (Cat.crossDualV dimE (Cat.side m) Y)
          (NVal.idOn [Cat.colourLetter (Cat.side m) false]))
        (NVal.tensor (NVal.idOn Y) (optVal (Cat.inclusionAdj (Cat.side m) nn)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (Cat.wl nn)))))

/-! ## The entries of the composite -/

variable (d : ℕ → ℕ)

theorem beta_x1_f (C1 : NVal) (Y : Word) {x av al : Letter} (hs : C1.src = [x]) (ht : C1.tgt = [av, al])
    {i k : List ℕ} (lk : k.length = Y.length) (n v u : ℕ) :
    (NVal.tensor C1 (NVal.idOn Y)).f ([v] ++ ([u] ++ k)) ([n] ++ i) =
      C1.f [v, u] [n] * (if k = i then 1 else 0) := by
  obtain ⟨cs, ct, cf⟩ := C1
  dsimp only at hs ht; subst hs ht
  simp [NVal.tensor_f, NVal.idOn]

theorem beta_x2_f (R : NVal) (Y : Word) {av al : Letter} (hs : R.src = al :: Y) (ht : R.tgt = Y ++ [al])
    {i k : List ℕ} (lk : k.length = Y.length) (v' v u a : ℕ) :
    (NVal.tensor (NVal.idOn [av]) R).f ([v'] ++ (k ++ [a])) ([v] ++ ([u] ++ i)) =
      (if v' = v then 1 else 0) * R.f (k ++ [a]) ([u] ++ i) := by
  obtain ⟨rs, rt, rf⟩ := R
  dsimp only at hs ht; subst hs ht
  simp [NVal.tensor_f, NVal.idOn]

theorem beta_x3_f (Dv : NVal) (Y : Word) {av al : Letter} (hs : Dv.src = av :: Y) (ht : Dv.tgt = Y ++ [av])
    {k r : List ℕ} (lk : k.length = Y.length) (lr : r.length = Y.length) (v e a a' : ℕ) :
    (NVal.tensor Dv (NVal.idOn [al])).f ((r ++ [e]) ++ [a']) ([v] ++ (k ++ [a])) =
      Dv.f (r ++ [e]) ([v] ++ k) * (if a' = a then 1 else 0) := by
  obtain ⟨ds, dt, df⟩ := Dv
  dsimp only at hs ht; subst hs ht
  have h1 : (r ++ [e] ++ [a']).take (Y ++ [av]).length = r ++ [e] := by
    rw [List.take_left' (by simp [lr])]
  have h2 : (r ++ [e] ++ [a']).drop (Y ++ [av]).length = [a'] := by
    rw [List.drop_left' (by simp [lr])]
  have h3 : ([v] ++ (k ++ [a])).take (av :: Y).length = [v] ++ k := by simp [List.take_append, lk]
  have h4 : ([v] ++ (k ++ [a])).drop (av :: Y).length = [a] := by simp [List.drop_append, lk]
  simp only [NVal.tensor_f, NVal.idOn, h1, h2, h3, h4, List.cons.injEq, and_true]

theorem beta_x4_f (C2 : NVal) (Y : Word) {y av al : Letter} (hs : C2.src = [av, al]) (ht : C2.tgt = [y])
    {r r' : List ℕ} (lr : r.length = Y.length) (lr' : r'.length = Y.length) (m e a : ℕ) :
    (NVal.tensor (NVal.idOn Y) C2).f (r ++ [m]) (r' ++ [e] ++ [a]) = (if r = r' then 1 else 0) * C2.f [m] [e, a] := by
  obtain ⟨cs, ct, cf⟩ := C2
  dsimp only at hs ht; subst hs ht
  simp [NVal.tensor_f, NVal.idOn, lr, lr']

theorem fin_delta_left {n k : ℕ} (hk : k < n) (g : ℕ → ℂ) :
    ∑ a : Fin n, (if a.val = k then (1 : ℂ) else 0) * g a.val = g k := sum_fin_delta hk g

/-- **The entry of the composite of the inverse map `β`**: the inclusion `C₁`, the passage `R` beside the dual colour,
the passage `D` beside the colour and the adjoint `C₂`, at the input `n :: i` and the output `r ++ [m]`, summed over
the colours `v, u` after the inclusion, the string `k` between the passages and the colours `a, e` before the
adjoint. -/
theorem betaShape_f (C1 R Dv C2 : NVal) (Y : Word) {x y av al : Letter} (h1s : C1.src = [x])
    (h1t : C1.tgt = [av, al]) (hRs : R.src = al :: Y) (hRt : R.tgt = Y ++ [al]) (hDs : Dv.src = av :: Y)
    (hDt : Dv.tgt = Y ++ [av]) (h2s : C2.src = [av, al]) (h2t : C2.tgt = [y]) {n m : ℕ} {i r : List ℕ}
    (vi : Valid d Y i) (vr : Valid d Y r) :
    (NVal.comp d (NVal.tensor C1 (NVal.idOn Y)) (NVal.comp d (NVal.tensor (NVal.idOn [av]) R)
      (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2)))).f (r ++ [m]) ([n] ++ i) =
      ∑ v : Fin (d av.1), ∑ u : Fin (d al.1), sumOver d Y fun k => ∑ a : Fin (d al.1), ∑ e : Fin (d av.1),
        C2.f [m] [e.val, a.val] * Dv.f (r ++ [e.val]) ([v.val] ++ k) *
          (R.f (k ++ [a.val]) ([u.val] ++ i) * C1.f [v.val, u.val] [n]) := by
  have li := valid_length vi
  have lr := valid_length vr
  have w1 : (NVal.tensor C1 (NVal.idOn Y)).tgt = [av] ++ ([al] ++ Y) := by simp [NVal.tensor, NVal.idOn, h1t]
  have w2 : (NVal.tensor (NVal.idOn [av]) R).tgt = [av] ++ (Y ++ [al]) := by simp [NVal.tensor, NVal.idOn, hRt]
  have w3 : (NVal.tensor Dv (NVal.idOn [al])).tgt = (Y ++ [av]) ++ [al] := by simp [NVal.tensor, NVal.idOn, hDt]
  have e1 : (NVal.tensor C1 (NVal.idOn Y)).tgt = (NVal.comp d (NVal.tensor (NVal.idOn [av]) R)
      (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2))).src := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, h1t, hRs]
  have e2 : (NVal.tensor (NVal.idOn [av]) R).tgt =
      (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2)).src := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, hRt, hDs]
  have e3 : (NVal.tensor Dv (NVal.idOn [al])).tgt = (NVal.tensor (NVal.idOn Y) C2).src := by
    simp [NVal.tensor, NVal.idOn, hDt, h2s]
  -- the innermost composite
  have i3 : ∀ (v a : ℕ) (k : List ℕ), k.length = Y.length → a < d al.1 →
      (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2)).f (r ++ [m]) ([v] ++ (k ++ [a])) =
        ∑ e : Fin (d av.1), C2.f [m] [e.val, a] * Dv.f (r ++ [e.val]) ([v] ++ k) := by
    intro v a k lk ha
    rw [NVal.comp_f_plus d e3, w3]
    simp only [sumOver_app, sumOver_one]
    rw [← sumOver_delta_l d Y r vr (fun r' => ∑ e : Fin (d av.1), C2.f [m] [e.val, a] * Dv.f (r' ++ [e.val]) ([v] ++ k))]
    refine sumOver_congr d Y fun r' hr' => ?_
    have lr' := valid_length hr'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · rw [beta_x4_f C2 Y h2s h2t lr lr', beta_x3_f Dv Y hDs hDt lk lr']
      simp only [if_true]
      ring
    · intro a' _ ha'
      have : ¬ a'.val = a := fun h => ha' (Fin.ext h)
      rw [beta_x3_f Dv Y hDs hDt lk lr']
      simp [this]
    · simp
  -- the middle composite
  have i2 : ∀ (v u : ℕ), v < d av.1 →
      (NVal.comp d (NVal.tensor (NVal.idOn [av]) R)
        (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2))).f (r ++ [m]) ([v] ++ ([u] ++ i)) =
        sumOver d Y fun k => ∑ a : Fin (d al.1), ∑ e : Fin (d av.1),
          C2.f [m] [e.val, a.val] * Dv.f (r ++ [e.val]) ([v] ++ k) * R.f (k ++ [a.val]) ([u] ++ i) := by
    intro v u hv
    rw [NVal.comp_f_plus d e2, w2]
    simp only [sumOver_app, sumOver_one]
    rw [Finset.sum_eq_single ⟨v, hv⟩]
    · refine sumOver_congr d Y fun k hk => ?_
      have lk := valid_length hk
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [i3 v a.val k lk a.isLt, beta_x2_f R Y hRs hRt lk v v u a.val, Finset.sum_mul]
      simp
    · intro v' _ hv'
      have : ¬ v'.val = v := fun h => hv' (Fin.ext h)
      rw [← sumOver_zero_v d Y]
      refine sumOver_congr d Y fun k hk => Finset.sum_eq_zero fun a _ => ?_
      rw [beta_x2_f R Y hRs hRt (valid_length hk) v'.val v u a.val]
      simp [this]
    · simp
  rw [NVal.comp_f_plus d e1, w1]
  simp only [sumOver_app, sumOver_one]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcongr : ∀ k1, Valid d Y k1 →
      (NVal.comp d (NVal.tensor (NVal.idOn [av]) R)
        (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2))).f (r ++ [m])
          ([v.val] ++ ([u.val] ++ k1)) * (NVal.tensor C1 (NVal.idOn Y)).f ([v.val] ++ ([u.val] ++ k1)) ([n] ++ i) =
        (NVal.comp d (NVal.tensor (NVal.idOn [av]) R)
          (NVal.comp d (NVal.tensor Dv (NVal.idOn [al])) (NVal.tensor (NVal.idOn Y) C2))).f (r ++ [m])
            ([v.val] ++ ([u.val] ++ k1)) * C1.f [v.val, u.val] [n] * (if k1 = i then 1 else 0) := by
    intro k1 hk1
    rw [beta_x1_f C1 Y h1s h1t (valid_length hk1)]
    ring
  rw [sumOver_congr d Y hcongr, sumOver_delta_r d Y i vi, i2 v.val u.val v.isLt, sumOver_mul_right' d Y]
  refine sumOver_congr d Y fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem valid_dim_congr {d d' : ℕ → ℕ} : ∀ {W : Word} {l : List ℕ}, (∀ a ∈ W, d a.1 = d' a.1) →
    Valid d W l → Valid d' W l
  | [], _, _, .nil => .nil
  | a :: W, _, hW, .cons h1 h2 =>
      .cons (hW a List.mem_cons_self ▸ h1) (valid_dim_congr (fun b hb => hW b (List.mem_cons_of_mem _ hb)) h2)

theorem sumOver_fsum_C {ι : Type} [Fintype ι] (d : ℕ → ℕ) (W : Word) (F : ι → List ℕ → ℂ) :
    sumOver d W (fun l => ∑ x : ι, F x l) = ∑ x : ι, sumOver d W (F x) := by
  induction W generalizing F with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih _

theorem sumOver_mul_left_C (d : ℕ → ℕ) (W : Word) (c : ℂ) (F : List ℕ → ℂ) :
    sumOver d W (fun l => c * F l) = c * sumOver d W F := by
  induction W generalizing F with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => ih _

end Generic

/-! ## The inclusions at the coordinates of the currents -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)

/-- **The closure of the chart of a vacuum is the conjugate coordinate of its current**: at the
colour legs `[a, b]` of `[A^∨, A]` and the index `t` of the current, `conj (M_t(b, a))`. -/
theorem closure_coord (s : Bool) {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) (t a b : ℕ) (ha : a < q) (hb : b < q) :
    (𝕋).alphabet.coupon ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart ω)))
        [((routeExtraction X).vacLetter ω, true)] [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false]
        [a, b] [t] =
      star ((routeLetters X).strandCoord s ((routeExtraction X).vacLetter ω) t b a) := by
  rw [(𝕋).alphabet_coupon_islandLabel]
  have e := (𝕋).islandCloseEntry s ((routeExtraction X).vacLetter ω) _ ((routeIslands X s).chartMem ω hω) t a b
  refine e.trans ?_
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨M, rfl⟩ := (routeTableInputs X).mem_vacua fit s ω hω
  have hch : (routeIslands X s).chart (EvenTableInputs.labelNumber
      (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) =
      EvenTableInputs.labelNumber (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) :=
    EvenTableInputs.atVacuum_number (St := NormalState D period) (Cat := SeedCat D period) s
      (fun M => EvenTableInputs.labelNumber (.chart s M : TableLabel (TableBank DL DR) (NormalState D period)
        (SeedCat D period))) 0 M
  rw [hch, fit.coupon, routeExtraction_vacLetter X s M]
  have hc := (routeTableInputs X).tableCoupon_chart s M t ⟨b, hb⟩ ⟨a, ha⟩
  have hst := fit.strand s
  have hw : [((routeLetters X).bankN s M, false), (if s = true then (𝕋).L.strandR else (𝕋).L.strandL, true),
      (if s = true then (𝕋).L.strandR else (𝕋).L.strandL, false)] = (routeLetters X).chartWordOf s M := by
    have e : (if s = true then (𝕋).L.strandR else (𝕋).L.strandL) = (𝕋).L.strand s := by cases s <;> rfl
    rw [e, hst]; rfl
  rw [hw]
  refine hc.trans ?_
  congr 1
  have e := (routeLetters X).strandCoord_fin s M t ⟨b, hb⟩ ⟨a, ha⟩
  refine Eq.trans ?_ e.symm
  cases s <;> rfl

local notation "κR" => routeKeyData X (routeTyping X)
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

/-- A bank wire type lies on the side of its bank. -/
theorem side_bankWire {s : Bool} {w : ℕ} (hw : w ∈ (routeBanks X).banks s) : (𝒞).side (w, false) = s := by
  obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hw
  have hd := (bankBlock_digits s ω).2.2
  show decide (bankBlock s ω ∈ (routeBanks X).banks true) = s
  cases s
  · refine decide_eq_false fun h => ?_
    obtain ⟨ω', -, e⟩ := List.mem_map.1 h
    have := (bankBlock_digits true ω').2.2
    rw [e, hd] at this
    exact absurd this (by decide)
  · exact decide_eq_true hw

/-- **The inverse map `β` through the crossings of the colour is the transport with its current legs bent**
(Section 14.10, Lemma 14.43): at a bank wire `w` of the current `N` and a bank wire `b` of the current `M` of the same
side, with `N` the transport of `M` past a string `Y` of old letters, the map `N^∨ Y → Y M^∨` written with the
inclusions and the crossings of the colour is `transV Y M : Y M → N Y` with its two current legs bent. -/
theorem betaInvRV_eqOn_bend (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) (s : Bool) {w b M : ℕ}
    (hw : w ∈ (routeBanks X).banks s) (hb : b ∈ (routeBanks X).banks s) (hM : (routeBlocks X).wl b = [(M, true)])
    (hN : (routeBlocks X).wl w = [(trW (routeTr κR) Y M, true)]) :
    NVal.EqOn (𝕋).alphabet.dim ((𝒞).betaInvRV (𝕋).alphabet.dim Y (w, false) (b, false))
      (currentBendV (𝕋).alphabet.dim ((𝒞).transV Y M) Y (trW (routeTr κR) Y M) M) := by
  have hsd := side_bankWire X hw
  obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp
    (plusCatalogue_inclusion_isSome X (routeBlocks X) (routeBanks X) s hw)
  obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp
    (plusCatalogue_inclusionAdj_isSome X (routeBlocks X) (routeBanks X) s hb)
  have r1 := reading_inclusion X (routeBlocks X) (routeBanks X) s w hk1
  have r2 := reading_inclusionAdj X (routeBlocks X) (routeBanks X) s b hk2
  set N := trW (routeTr κR) Y M with hNdef
  have wlw : flatLetter (routeBlocks X).wl (w, false) = [(N, true)] := hN
  have wlb : flatLetter (routeBlocks X).wl (b, false) = [(M, true)] := hM
  have hcA : (𝒞).colourLetter s false = colourAt X (routeTyping X) s false := rfl
  have hcAv : (𝒞).colourLetter s true = colourAt X (routeTyping X) s true := rfl
  -- the pieces
  set R := (𝒞).crossRight1V (𝕋).alphabet.dim s false Y with hRdef
  set Dv := (𝒞).crossDualV (𝕋).alphabet.dim s Y with hDdef
  have hRs : R.src = colourAt X (routeTyping X) s false :: Y := crossRight1V_src s false Y
  have hRt : R.tgt = Y ++ [colourAt X (routeTyping X) s false] := crossRight1V_tgt s false Y
  have hDs : Dv.src = colourAt X (routeTyping X) s true :: Y := currentBendV_src _ _ _ _ _
  have hDt : Dv.tgt = Y ++ [colourAt X (routeTyping X) s true] := currentBendV_tgt _ _ _ _ _
  have hB0 : (𝒞).betaInvRV (𝕋).alphabet.dim Y (w, false) (b, false) =
      NVal.comp (𝕋).alphabet.dim (NVal.tensor (couponVal (P := plusDataKit X (routeBlocks X) (routeBanks X)) k1
          (flatLetter (routeBlocks X).wl (w, false)) [colourAt X (routeTyping X) s true, kitColour X s]) (NVal.idOn Y))
        (NVal.comp (𝕋).alphabet.dim (NVal.tensor (NVal.idOn [colourAt X (routeTyping X) s true]) R)
          (NVal.comp (𝕋).alphabet.dim (NVal.tensor Dv (NVal.idOn [colourAt X (routeTyping X) s false]))
            (NVal.tensor (NVal.idOn Y) (couponVal (P := plusDataKit X (routeBlocks X) (routeBanks X)) k2
              [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter (routeBlocks X).wl (b, false)))))) := by
    unfold PlusCatalogue.betaInvRV
    rw [hsd, hk1, hk2]
    rfl
  rw [hB0]
  refine (NVal.EqOn.comp (NVal.EqOn.tensor r1 (NVal.EqOn.refl (d := (𝕋).alphabet.dim) (NVal.idOn Y)))
    (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _)
      (NVal.EqOn.tensor (NVal.EqOn.refl (d := (𝕋).alphabet.dim) (NVal.idOn Y)) r2)
      (by simp [NVal.tensor, NVal.idOn, couponVal, hDt]))
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, hRt, hDs]))
    (by simp [NVal.tensor, NVal.idOn, NVal.comp, couponVal, hRs])).trans ?_
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, wlw, currentBendV_src],
    by simp [NVal.comp, NVal.tensor, NVal.idOn, wlb, currentBendV_tgt], fun o i ho hi => ?_⟩
  rw [show ∀ x : NVal, (NVal.comp (𝕋).alphabet.dim x (NVal.comp (𝕋).alphabet.dim
      (NVal.tensor (NVal.idOn [colourAt X (routeTyping X) s true]) R)
      (NVal.comp (𝕋).alphabet.dim (NVal.tensor Dv (NVal.idOn [colourAt X (routeTyping X) s false]))
        (NVal.tensor (NVal.idOn Y) ⟨[colourAt X (routeTyping X) s true, kitColour X s],
          flatLetter (routeBlocks X).wl (b, false), fun o i => starRingEnd ℂ ((routeLetters X).K.complexEmbedding
            ((𝕋).alphabet.coupon ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart
              ((routeBanks X).vacOf b)))) ((routeBlocks X).wl b)
              [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] i o))⟩)))).tgt =
      Y ++ [(M, true)] from fun x => by simp [NVal.comp, NVal.tensor, NVal.idOn, wlb]] at ho
  simp only [NVal.comp, NVal.tensor, NVal.idOn, wlw] at hi
  obtain ⟨r, mm, rfl, vr, vmm⟩ := valid_split _ ho
  obtain ⟨nn0, i', rfl, vnn, vi'⟩ := valid_split _ hi
  obtain ⟨m, rfl, hm⟩ := valid_one' _ vmm
  obtain ⟨n, rfl, hn⟩ := valid_one' _ vnn
  rw [betaShape_f (𝕋).alphabet.dim _ R Dv _ Y (x := (N, true)) (y := (M, true)) wlw rfl hRs hRt hDs hDt rfl wlb vi' vr]
  conv_rhs => rw [show ([n] ++ i') = n :: i' from rfl]
  rw [currentBendV_f (𝕋).alphabet.dim ((𝒞).transV Y M) Y N M rfl rfl hn hm vi' vr]
  -- the vacua of the two bank wires and their currents
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨ω, hω, hωw⟩ := List.mem_map.1 hw
  obtain ⟨ω', hω', hωb⟩ := List.mem_map.1 hb
  have hvw : (routeBanks X).vacOf w = ω := by rw [← hωw]; exact (bankBlock_digits s ω).2.1
  have hvb : (routeBanks X).vacOf b = ω' := by rw [← hωb]; exact (bankBlock_digits s ω').2.1
  have hNω : (routeExtraction X).vacLetter ω = N := by
    have e := hN
    rw [(routeBanks X).bankWord s w hw, hvw] at e
    simpa using e
  have hMω : (routeExtraction X).vacLetter ω' = M := by
    have e := hM
    rw [(routeBanks X).bankWord s b hb, hvb] at e
    simpa using e
  have hMs : M ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s := by
    obtain ⟨A, rfl⟩ := (routeTableInputs X).mem_vacua fit s ω' hω'
    rw [← hMω, routeExtraction_vacLetter X s A]
    exact ⟨A, rfl⟩
  have hMb : M ∈ (routeLetters X).bankLetterList := by
    obtain ⟨A, rfl⟩ := (routeTableInputs X).mem_vacua fit s ω' hω'
    rw [← hMω, routeExtraction_vacLetter X s A]
    exact (routeLetters X).mem_bankLetterList.mpr ⟨s, A, rfl⟩
  have hNe : N = trW (routeLetters X).letterTr Y M := (routeTrW X (routeTyping X) Y hY M hMb).1
  have hq : (𝕋).q = q := fit.colours
  have hdc : ∀ c : Bool, (𝕋).alphabet.dim (colourAt X (routeTyping X) s c).1 = q := fun c =>
    ((𝕋).dim_strand s).trans hq
  -- the entries of the pieces
  have p1 : ∀ v u : ℕ, v < q → u < q →
      (routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0
        ((routeIslands X s).chart ((routeBanks X).vacOf w)))) ((routeBlocks X).wl w)
        [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] [v, u] [n]) =
      (routeLetters X).K.complexEmbedding (star ((routeLetters X).strandCoord s N n u v)) := by
    intro v u hv hu
    rw [hvw, (routeBanks X).bankWord s w hw, hvw, closure_coord X s hω n v u hv hu, hNω]
  have p2 : ∀ e a : ℕ, e < q → a < q →
      starRingEnd ℂ ((routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0
        ((routeIslands X s).chart ((routeBanks X).vacOf b)))) ((routeBlocks X).wl b)
        [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] [e, a] [m])) =
      (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord s M m a e) := by
    intro e a he ha
    rw [hvb, (routeBanks X).bankWord s b hb, hvb, closure_coord X s hω' m e a he ha, hMω,
      (routeLetters X).star_emb]
    simp
  have p3 : ∀ (k : List ℕ) (a u : ℕ), Valid (𝕋).alphabet.dim Y k → a < q → u < q →
      R.f (k ++ [a]) ([u] ++ i') =
        (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Y a u k i') := by
    intro k a u vk ha hu
    exact crossRight1V_f X (routeBlocks X) (routeBanks X) s Y hY vk vi' (by rw [hq]; exact ha) (by rw [hq]; exact hu)
  have p4 : ∀ (k : List ℕ) (e v : ℕ), Valid (𝕋).alphabet.dim Y k → e < q → v < q →
      Dv.f (r ++ [e]) ([v] ++ k) =
        (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((𝕋).pass s) Y e v r k) := by
    intro k e v vk he hv
    have hP := crossLeftV_eqOn X (routeBlocks X) (routeBanks X) s [Y] (by simpa using hY)
    have hPs : ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).src = Y ++ [(((𝒞).colour s).1, false)] := by
      rw [hP.1]; simp; rfl
    have hPt : ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]).tgt = (((𝒞).colour s).1, false) :: Y := by
      rw [hP.2.1]; simp; rfl
    have hv' : v < (𝕋).alphabet.dim ((𝒞).colour s).1 := by rw [show ((𝒞).colour s).1 = (colourAt X (routeTyping X) s false).1 from rfl, hdc false]; exact hv
    have he' : e < (𝕋).alphabet.dim ((𝒞).colour s).1 := by rw [show ((𝒞).colour s).1 = (colourAt X (routeTyping X) s false).1 from rfl, hdc false]; exact he
    show (currentBendV (𝕋).alphabet.dim ((𝒞).crossLeftV (𝕋).alphabet.dim s false [Y]) Y ((𝒞).colour s).1
      ((𝒞).colour s).1).f (r ++ [e]) (v :: k) = _
    rw [currentBendV_f _ _ Y _ _ hPs hPt hv' he' vk vr]
    rw [hP.2.2 (v :: r) (k ++ [e]) (by rw [hPt]; exact List.Forall₂.cons hv' vr)
      (by rw [hPs]; exact List.rel_append vk (List.Forall₂.cons he' List.Forall₂.nil))]
    have lk := valid_length vk
    simp [crossG, lk]
  have pT : ((𝒞).transV Y M).f (n :: r) (i' ++ [m]) = (routeLetters X).K.complexEmbedding
      (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y M
        (n :: r) (i' ++ [m])) := by
    have hT := reading_transV X (routeBlocks X) (routeBanks X) Y M hY hMb
    rw [hT.2.2 (n :: r) (i' ++ [m]) (by exact List.Forall₂.cons hn vr)
      (by exact List.rel_append vi' (List.Forall₂.cons hm List.Forall₂.nil))]
    show (routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon (𝕋).transportLabel (Y ++ [(M, false)])
      ((N, false) :: Y) (n :: r) (i' ++ [m])) = _
    rw [hNe, routeTransport_coupon X (routeTyping X) Y M]
  rw [pT]
  have hst : (𝕋).alphabet.dim ((𝕋).L.strand s) = q := ((𝕋).dim_strand s).trans hq
  rw [show (colourAt X (routeTyping X) s true).1 = ((𝕋).L.strand s) from rfl,
    show (colourAt X (routeTyping X) s false).1 = ((𝕋).L.strand s) from rfl, hst]
  have hpass : (𝕋).pass = (routeLetters X).pass := fit.pass
  -- the left side at the coordinates
  refine Eq.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => sumOver_congr _ Y fun k vk =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
      (by dsimp only
          rw [p2 e.val a.val e.isLt a.isLt, p4 k e.val v.val vk e.isLt v.isLt, p3 k a.val u.val vk a.isLt u.isLt,
            p1 v.val u.val v.isLt u.isLt, hq, hpass] :
        _ = (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord s M m a.val e.val) *
          (routeLetters X).K.complexEmbedding (wordBlock q ((routeLetters X).pass s) Y e.val v.val r k) *
          ((routeLetters X).K.complexEmbedding (wordBlock q ((routeLetters X).pass s) Y a.val u.val k i') *
            (routeLetters X).K.complexEmbedding (star ((routeLetters X).strandCoord s N n u.val v.val))))) ?_
  -- the right side from the range equation
  have hdE : ∀ a ∈ Y, (𝕋).alphabet.dim a.1 = (routeLetters X).dim a.1 := fun a ha =>
    ((𝕋).dim_old (hY a ha)).trans (congrFun fit.dim a.1)
  have hMo : M ∈ (𝕋).oldLetters := routeBankLetter_old X (routeTyping X) hMb
  have hNb : N ∈ (routeLetters X).bankLetterList := by rw [hNe]; exact (routeTrW X (routeTyping X) Y hY M hMb).2
  have hNo : N ∈ (𝕋).oldLetters := routeBankLetter_old X (routeTyping X) hNb
  have hm' : m < (routeLetters X).dim M := by
    rw [← congrFun fit.dim M, ← (𝕋).dim_old hMo]; exact hm
  have hn' : n < (routeLetters X).dim (trW (routeLetters X).letterTr Y M) := by
    rw [← hNe, ← congrFun fit.dim N, ← (𝕋).dim_old hNo]; exact hn
  rw [← cableW_transport (routeLetters X) s M hMs Y hY (valid_dim_congr hdE vr) (valid_dim_congr hdE vi') hm' hn',
    ← hNe]
  simp only [cableW, map_sum, map_mul, map_sumOver]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sumOver_dim_congr _ _ Y hdE, sumOver_fsum_C]
  simp only [sumOver_fsum_C]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sumOver_mul_right' (routeLetters X).dim Y, ← sumOver_mul_left_C]
  exact sumOver_congr _ Y fun k _ => by ring

end Route

end SymPlGH.Paper.Section14Record
