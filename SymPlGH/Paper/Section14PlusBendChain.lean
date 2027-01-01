module

public import SymPlGH.Paper.Section14RecordPlusBankBend
public import SymPlGH.Paper.Section14RecordPlusValueSides
public import SymPlGH.Paper.Section14PlusValueFacts

/-!
# The bent transports along a string (Lemma 14.36, with Lemma 14.43)

The transport `T : Y M → N Y` of a bank current past a string, with its two current legs bent, is
`currentBendV T Y N M : N^∨ Y → Y M^∨`. Bending commutes with composing along a concatenation: the bent transport past
`Y₁` beside `Y₂`, then `Y₁` beside the bent transport past `Y₂`, is the bent composite (`currentBendV_comp_eqOn`). So
the bent transports past the ports of a list, one port after the other with the currents carried past the later
ports (`bendChainV`), make the bent transport past the string of the list (`bendChainV_eqOn`). A compressed expression
with its current legs bent as in the sides of the expansion denotes the bent value (`cden_currentBend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

/-- A sum against the delta at a valid index list, the delta first. -/
theorem sumOver_delta_first (W : Word) (y : List ℕ) (vy : Valid d W y) (f : List ℕ → ℂ) :
    sumOver d W (fun m => (if m = y then 1 else 0) * f m) = f y := by
  rw [← sumOver_delta_r d W y vy f]
  exact sumOver_congr d W fun m _ => mul_comm _ _

/-- **Bending commutes with composing along a concatenation**: for transports `T₁ : Y₁ K → N Y₁` and
`T₂ : Y₂ M → K Y₂`, the bent `T₁` beside `Y₂`, then `Y₁` beside the bent `T₂`, is the bent composite
`(Y₁ ⊗ T₂) ; (T₁ ⊗ Y₂)`. -/
theorem currentBendV_comp_eqOn (T₁ T₂ : NVal) (Y₁ Y₂ : Word) (N K M : ℕ) (h1s : T₁.src = Y₁ ++ [(K, false)])
    (h1t : T₁.tgt = (N, false) :: Y₁) (h2s : T₂.src = Y₂ ++ [(M, false)]) (h2t : T₂.tgt = (K, false) :: Y₂) :
    NVal.EqOn d (NVal.comp d (NVal.tensor (currentBendV d T₁ Y₁ N K) (NVal.idOn Y₂))
        (NVal.tensor (NVal.idOn Y₁) (currentBendV d T₂ Y₂ K M)))
      (currentBendV d (NVal.comp d (NVal.tensor (NVal.idOn Y₁) T₂) (NVal.tensor T₁ (NVal.idOn Y₂))) (Y₁ ++ Y₂) N M) := by
  have hTs : (NVal.comp d (NVal.tensor (NVal.idOn Y₁) T₂) (NVal.tensor T₁ (NVal.idOn Y₂))).src =
      (Y₁ ++ Y₂) ++ [(M, false)] := by simp [NVal.comp, NVal.tensor, NVal.idOn, h2s]
  have hTt : (NVal.comp d (NVal.tensor (NVal.idOn Y₁) T₂) (NVal.tensor T₁ (NVal.idOn Y₂))).tgt =
      (N, false) :: (Y₁ ++ Y₂) := by simp [NVal.comp, NVal.tensor, NVal.idOn, h1t]
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, currentBendV_src],
    by simp [NVal.comp, NVal.tensor, NVal.idOn, currentBendV_tgt], fun o i ho hi => ?_⟩
  have ho' : Valid d (Y₁ ++ (Y₂ ++ [(M, true)])) o := by
    simpa [NVal.comp, NVal.tensor, NVal.idOn, currentBendV_tgt] using ho
  have hi' : Valid d ([(N, true)] ++ (Y₁ ++ Y₂)) i := by
    simpa [NVal.comp, NVal.tensor, NVal.idOn, currentBendV_src] using hi
  obtain ⟨v₁, o₂, rfl, hv₁, ho₂⟩ := valid_split d ho'
  obtain ⟨v₂, jj, rfl, hv₂, hjj⟩ := valid_split d ho₂
  obtain ⟨j, rfl, hj⟩ := valid_one' d hjj
  obtain ⟨ii, u, rfl, hii, hu⟩ := valid_split d hi'
  obtain ⟨i₀, rfl, hi₀⟩ := valid_one' d hii
  obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := valid_split d hu
  have lv₁ := valid_length hv₁
  have lv₂ := valid_length hv₂
  have lu₁ := valid_length hu₁
  have lu₂ := valid_length hu₂
  -- the right side
  have eR : (currentBendV d (NVal.comp d (NVal.tensor (NVal.idOn Y₁) T₂) (NVal.tensor T₁ (NVal.idOn Y₂)))
      (Y₁ ++ Y₂) N M).f (v₁ ++ (v₂ ++ [j])) ([i₀] ++ (u₁ ++ u₂)) =
      ∑ k : Fin (d K), T₁.f (i₀ :: v₁) (u₁ ++ [k.val]) * T₂.f (k.val :: v₂) (u₂ ++ [j]) := by
    rw [show v₁ ++ (v₂ ++ [j]) = (v₁ ++ v₂) ++ [j] by simp,
      show [i₀] ++ (u₁ ++ u₂) = i₀ :: (u₁ ++ u₂) from rfl,
      currentBendV_f d _ (Y₁ ++ Y₂) N M hTs hTt hi₀ hj (valid_append_iff.mpr ⟨_, _, rfl, hu₁, hu₂⟩)
        (valid_append_iff.mpr ⟨_, _, rfl, hv₁, hv₂⟩)]
    have e1 : (NVal.tensor (NVal.idOn Y₁) T₂).tgt = (NVal.tensor T₁ (NVal.idOn Y₂)).src := by
      simp [NVal.tensor, NVal.idOn, h2t, h1s]
    rw [NVal.comp_f_plus d e1]
    have w1 : (NVal.tensor (NVal.idOn Y₁) T₂).tgt = Y₁ ++ ([(K, false)] ++ Y₂) := by
      simp [NVal.tensor, NVal.idOn, h2t]
    rw [w1, sumOver_app]
    simp only [sumOver_app, sumOver_one]
    have term : ∀ a, Valid d Y₁ a → ∀ (k : ℕ) (c : List ℕ), Valid d Y₂ c →
        (NVal.tensor T₁ (NVal.idOn Y₂)).f (i₀ :: (v₁ ++ v₂)) (a ++ ([k] ++ c)) *
          (NVal.tensor (NVal.idOn Y₁) T₂).f (a ++ ([k] ++ c)) ((u₁ ++ u₂) ++ [j]) =
        (if a = u₁ then 1 else 0) * ((if v₂ = c then 1 else 0) *
          (T₁.f (i₀ :: v₁) (a ++ [k]) * T₂.f (k :: c) (u₂ ++ [j]))) := by
      intro a ha k c hc
      have la := valid_length ha
      have lc := valid_length hc
      simp only [NVal.tensor_f, NVal.idOn, h1s, h1t, h2s, h2t, List.length_cons, List.length_append,
        List.length_singleton, List.length_nil, Nat.zero_add]
      have t1 : (i₀ :: (v₁ ++ v₂)).take (Y₁.length + 1) = i₀ :: v₁ := by simp [lv₁]
      have d1 : (i₀ :: (v₁ ++ v₂)).drop (Y₁.length + 1) = v₂ := by simp [lv₁]
      have t2 : (a ++ ([k] ++ c)).take (Y₁.length + 1) = a ++ [k] := by
        rw [← List.append_assoc]; exact List.take_left' (by simp [la])
      have d2 : (a ++ ([k] ++ c)).drop (Y₁.length + 1) = c := by
        rw [← List.append_assoc]; exact List.drop_left' (by simp [la])
      have t3 : (a ++ ([k] ++ c)).take Y₁.length = a := List.take_left' la
      have d3 : (a ++ ([k] ++ c)).drop Y₁.length = k :: c := List.drop_left' la
      have t4 : ((u₁ ++ u₂) ++ [j]).take Y₁.length = u₁ := by
        rw [List.append_assoc]; exact List.take_left' lu₁
      have d4 : ((u₁ ++ u₂) ++ [j]).drop Y₁.length = u₂ ++ [j] := by
        rw [List.append_assoc]; exact List.drop_left' lu₁
      simp only [t1, d1, t2, d2, t3, d3, t4, d4]
      by_cases h1 : a = u₁ <;> by_cases h2 : v₂ = c <;> simp [h1, h2] <;> ring
    rw [sumOver_congr d Y₁ fun a ha => Finset.sum_congr rfl fun k _ => sumOver_congr d Y₂ fun c hc =>
      term a ha k.val c hc]
    simp only [sumOver_mul_left, ← Finset.mul_sum]
    rw [sumOver_delta_first d Y₁ u₁ hu₁]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun c => (if v₂ = c then (1 : ℂ) else 0) * (T₁.f (i₀ :: v₁) (u₁ ++ [k.val]) *
        T₂.f (k.val :: c) (u₂ ++ [j]))) = fun c => (if v₂ = c then (1 : ℂ) else 0) *
        (T₁.f (i₀ :: v₁) (u₁ ++ [k.val]) * T₂.f (k.val :: c) (u₂ ++ [j])) from rfl,
      sumOver_delta_l d Y₂ v₂ hv₂]
  -- the left side
  have eL : (NVal.comp d (NVal.tensor (currentBendV d T₁ Y₁ N K) (NVal.idOn Y₂))
      (NVal.tensor (NVal.idOn Y₁) (currentBendV d T₂ Y₂ K M))).f (v₁ ++ (v₂ ++ [j])) ([i₀] ++ (u₁ ++ u₂)) =
      ∑ k : Fin (d K), T₁.f (i₀ :: v₁) (u₁ ++ [k.val]) * T₂.f (k.val :: v₂) (u₂ ++ [j]) := by
    have e1 : (NVal.tensor (currentBendV d T₁ Y₁ N K) (NVal.idOn Y₂)).tgt =
        (NVal.tensor (NVal.idOn Y₁) (currentBendV d T₂ Y₂ K M)).src := by
      simp [NVal.tensor, NVal.idOn, currentBendV_src, currentBendV_tgt]
    rw [NVal.comp_f_plus d e1]
    have w1 : (NVal.tensor (currentBendV d T₁ Y₁ N K) (NVal.idOn Y₂)).tgt = Y₁ ++ ([(K, true)] ++ Y₂) := by
      simp [NVal.tensor, NVal.idOn, currentBendV_tgt]
    rw [w1, sumOver_app]
    simp only [sumOver_app, sumOver_one]
    have term : ∀ a, Valid d Y₁ a → ∀ (k : Fin (d K)) (c : List ℕ), Valid d Y₂ c →
        (NVal.tensor (NVal.idOn Y₁) (currentBendV d T₂ Y₂ K M)).f (v₁ ++ (v₂ ++ [j])) (a ++ ([k.val] ++ c)) *
          (NVal.tensor (currentBendV d T₁ Y₁ N K) (NVal.idOn Y₂)).f (a ++ ([k.val] ++ c)) ([i₀] ++ (u₁ ++ u₂)) =
        (if v₁ = a then 1 else 0) * ((if c = u₂ then 1 else 0) *
          (T₁.f (i₀ :: a) (u₁ ++ [k.val]) * T₂.f (k.val :: v₂) (c ++ [j]))) := by
      intro a ha k c hc
      have la := valid_length ha
      have lc := valid_length hc
      simp only [NVal.tensor_f, NVal.idOn, currentBendV_src, currentBendV_tgt, List.length_cons,
        List.length_append, List.length_singleton, List.length_nil, Nat.zero_add]
      have t1 : (v₁ ++ (v₂ ++ [j])).take Y₁.length = v₁ := List.take_left' lv₁
      have d1 : (v₁ ++ (v₂ ++ [j])).drop Y₁.length = v₂ ++ [j] := List.drop_left' lv₁
      have t3 : (a ++ ([k.val] ++ c)).take Y₁.length = a := List.take_left' la
      have d3 : (a ++ ([k.val] ++ c)).drop Y₁.length = [k.val] ++ c := List.drop_left' la
      have t2 : (a ++ ([k.val] ++ c)).take (Y₁.length + 1) = a ++ [k.val] := by
        rw [← List.append_assoc]; exact List.take_left' (by simp [la])
      have d2 : (a ++ ([k.val] ++ c)).drop (Y₁.length + 1) = c := by
        rw [← List.append_assoc]; exact List.drop_left' (by simp [la])
      have t4 : ([i₀] ++ (u₁ ++ u₂)).take (1 + Y₁.length) = [i₀] ++ u₁ := by
        rw [← List.append_assoc]; exact List.take_left' (by simp [lu₁]; omega)
      have d4 : ([i₀] ++ (u₁ ++ u₂)).drop (1 + Y₁.length) = u₂ := by
        rw [← List.append_assoc]; exact List.drop_left' (by simp [lu₁]; omega)
      simp only [t1, d1, t3, d3, t2, d2, t4, d4]
      simp only [List.singleton_append]
      rw [currentBendV_f d T₂ Y₂ K M h2s h2t k.isLt hj hc hv₂,
        currentBendV_f d T₁ Y₁ N K h1s h1t hi₀ k.isLt hu₁ ha]
      by_cases h1 : v₁ = a <;> by_cases h2 : c = u₂ <;> simp [h1, h2] <;> ring
    rw [sumOver_congr d Y₁ fun a ha => Finset.sum_congr rfl fun k _ => sumOver_congr d Y₂ fun c hc =>
      term a ha k c hc]
    simp only [sumOver_mul_left, ← Finset.mul_sum]
    rw [sumOver_delta_l d Y₁ v₁ hv₁]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sumOver_delta_first d Y₂ u₂ hu₂]
  exact eL.trans eR.symm


/-! ## The bent expressions -/

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {ws : WordProgram}

/-- **An expression with its two current legs bent** past the ports `ps`, as in the sides of the expansion
(`PlusCatalogue.sideCore`): `x : Y M → N Y` becomes `N^∨ Y → Y M^∨`. -/
def bendE (Cat : PlusCatalogue P) (ws : WordProgram) (ps : List (ℕ × Bool)) (N M : ℕ) (x : CExpr P.R.signature) :
    CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
      (.tensor (Cat.idPorts ws ps) (.cup (Cat.leafAddr ws (M, false), false))))
    (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
        (.tensor x (.identity (Cat.leafAddr ws (M, true), false))))
      (.tensor (.cap (Cat.leafAddr ws (N, false), false))
        (.tensor (Cat.idPorts ws ps) (.identity (Cat.leafAddr ws (M, true), false)))))

/-- **An expression with its current legs bent denotes the bent value.** -/
theorem cden_currentBend (h : PieceHyps Cat ws dimE) {x : CExpr P.R.signature} {T : NVal}
    (hx : CDen (Cat.plusProgram ws) x T) (ps : List (ℕ × Bool)) {N M : ℕ}
    (hs : T.src = Cat.pws ws ps ++ [(M, false)]) (ht : T.tgt = (N, false) :: Cat.pws ws ps)
    (hNt : (N, true) ∈ Cat.letters) (hMt : (M, true) ∈ Cat.letters) :
    CDen (Cat.plusProgram ws) (bendE Cat ws ps N M x) (currentBendV dimE T (Cat.pws ws ps) N M) := by
  have hNf : (N, false) ∈ Cat.letters := Cat.letters_dual _ hNt
  have hMf : (M, false) ∈ Cat.letters := Cat.letters_dual _ hMt
  have leafW : ∀ a ∈ Cat.letters, portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] :=
    fun a ha => by simp [portWordAt, Cat.word_leafAddr _ _ ha]
  have lY := h.pws ps
  have iD := cden_idPorts h ps
  have iNt := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.leafAddr ws (N, true), false)
  rw [leafW _ hNt] at iNt
  have iMt := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.leafAddr ws (M, true), false)
  rw [leafW _ hMt] at iMt
  have uM := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.leafAddr ws (M, false), false)
    (h.dfits (by rw [leafW _ hMf]; simp [hMf]))
  rw [leafW _ hMf] at uM
  have kN := cden_cap (pw := Cat.plusProgram ws) h.turns (Cat.leafAddr ws (N, false), false)
    (h.dfits (by rw [leafW _ hNf]; simp [hNf]))
  rw [leafW _ hNf] at kN
  have c23 := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor hx iMt)) (cden_tensor kN (cden_tensor iD iMt))
    (by simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_one_letter, ht])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, ht, lY, hNt, hNf, hMt]))
  have cC := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor iD uM)) c23
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, dualWord_one_letter, hs])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY, hNt, hMf, hMt, dualWord_one_letter]))
  exact cC

/-! ## The bent transports along the ports of a list -/

/-- **The bent transports past the ports of a list**, one port after the other: the bent transport past the first
port of the current carried past the later ports, beside the later ports, then the first port beside the bent
transports past the later ports. -/
noncomputable def bendChainV (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (ws : WordProgram) :
    List (ℕ × Bool) → ℕ → NVal
  | [], M => NVal.idOn [(M, true)]
  | q :: rest, M =>
      NVal.comp dimE (NVal.tensor (currentBendV dimE (Cat.transV (portWordAt (Cat.plusProgram ws) q) (Cat.trF ws rest M))
          (portWordAt (Cat.plusProgram ws) q) (Cat.trF ws (q :: rest) M) (Cat.trF ws rest M)) (NVal.idOn (Cat.pws ws rest)))
        (NVal.tensor (NVal.idOn (portWordAt (Cat.plusProgram ws) q)) (bendChainV Cat dimE ws rest M))

theorem bendChainV_src : ∀ (ps : List (ℕ × Bool)) (M : ℕ),
    (bendChainV Cat dimE ws ps M).src = (Cat.trF ws ps M, true) :: Cat.pws ws ps
  | [], M => by simp [bendChainV, NVal.idOn, PlusCatalogue.trF, PlusCatalogue.pws]
  | q :: rest, M => by
      simp [bendChainV, NVal.comp, NVal.tensor, NVal.idOn, currentBendV_src, pws_cons]

theorem bendChainV_tgt : ∀ (ps : List (ℕ × Bool)) (M : ℕ),
    (bendChainV Cat dimE ws ps M).tgt = Cat.pws ws ps ++ [(M, true)]
  | [], M => by simp [bendChainV, NVal.idOn, PlusCatalogue.pws]
  | q :: rest, M => by
      simp [bendChainV, NVal.comp, NVal.tensor, NVal.idOn, bendChainV_tgt rest M, pws_cons]

/-- **Bending respects agreement on the indices of the strings.** -/
theorem currentBendV_congr {T T' : NVal} {Y : Word} {N M : ℕ} (e : NVal.EqOn dimE T T')
    (hs : T.src = Y ++ [(M, false)]) (ht : T.tgt = (N, false) :: Y) :
    NVal.EqOn dimE (currentBendV dimE T Y N M) (currentBendV dimE T' Y N M) := by
  have hs' : T'.src = Y ++ [(M, false)] := e.1 ▸ hs
  have ht' : T'.tgt = (N, false) :: Y := e.2.1 ▸ ht
  refine (currentBendV_eqOn dimE T Y N M hs ht).trans (NVal.EqOn.trans ?_
    (currentBendV_eqOn dimE T' Y N M hs' ht').symm)
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  obtain ⟨v, jj, rfl, hv, hjj⟩ := valid_split dimE ho
  obtain ⟨ii, u, rfl, hii, hu⟩ := valid_split dimE hi
  obtain ⟨j, rfl, hj⟩ := valid_one' dimE hjj
  obtain ⟨i₀, rfl, hi₀⟩ := valid_one' dimE hii
  have lv := valid_length hv
  show T.f (([i₀] ++ u).take 1 ++ (v ++ [j]).take Y.length) (([i₀] ++ u).drop 1 ++ (v ++ [j]).drop Y.length) =
    T'.f (([i₀] ++ u).take 1 ++ (v ++ [j]).take Y.length) (([i₀] ++ u).drop 1 ++ (v ++ [j]).drop Y.length)
  rw [List.take_left' lv, List.drop_left' lv]
  refine e.2.2 _ _ ?_ ?_
  · rw [ht]; exact List.Forall₂.cons hi₀ hv
  · rw [hs]; exact valid_append_iff.mpr ⟨_, _, rfl, hu, List.Forall₂.cons hj List.Forall₂.nil⟩

/-- **The bent transports past the ports of a list make the bent transport past its string** (with the transport of
the catalogue along a concatenation, at a bank current, past old letters). -/
theorem bendChainV_eqOn (F : KitAtTransFold Cat dimE) :
    ∀ (ps : List (ℕ × Bool)) (M : ℕ), (∀ a ∈ Cat.pws ws ps, a.1 ∈ Cat.oldNames) → Cat.bank M →
      NVal.EqOn dimE (bendChainV Cat dimE ws ps M)
        (currentBendV dimE (Cat.transV (Cat.pws ws ps) M) (Cat.pws ws ps) (Cat.trF ws ps M) M)
  | [], M, _, hM => by
      have e := F.transV_nil M hM
      have hs : (Cat.transV [] M).src = [] ++ [(M, false)] := by simp [PlusCatalogue.transV, tableVal]
      have ht : (Cat.transV [] M).tgt = (M, false) :: [] := by simp [PlusCatalogue.transV, tableVal, F.trW_nil]
      simp only [bendChainV, PlusCatalogue.pws, List.flatMap_nil, PlusCatalogue.trF]
      refine NVal.EqOn.symm ((currentBendV_eqOn dimE _ [] M M hs ht).trans ⟨rfl, rfl, fun o i ho hi => ?_⟩)
      obtain ⟨j, rfl, hj⟩ := valid_one' dimE (by simpa using ho)
      obtain ⟨i₀, rfl, hi₀⟩ := valid_one' dimE (by simpa using hi)
      show (Cat.transV [] M).f [i₀] [j] = (NVal.idOn [(M, true)]).f [j] [i₀]
      rw [e.2.2 [i₀] [j] (by rw [ht]; exact List.Forall₂.cons hi₀ List.Forall₂.nil)
        (by rw [hs]; exact List.Forall₂.cons hj List.Forall₂.nil)]
      simp [NVal.idOn, eq_comm]
  | q :: rest, M, hold, hM => by
      have holdR : ∀ a ∈ Cat.pws ws rest, a.1 ∈ Cat.oldNames := fun a ha => hold a (by rw [pws_cons]; simp [ha])
      have ih := bendChainV_eqOn F rest M holdR hM
      set Yq := portWordAt (Cat.plusProgram ws) q with hYq
      set Yr := Cat.pws ws rest with hYr
      set K := Cat.trF ws rest M with hK
      have hKt : K = Cat.trW Yr M := trF_eq F rest M
      have hT1s : (Cat.transV Yq K).src = Yq ++ [(K, false)] := by simp [PlusCatalogue.transV, tableVal]
      have hT1t : (Cat.transV Yq K).tgt = (Cat.trF ws (q :: rest) M, false) :: Yq := by
        simp [PlusCatalogue.transV, tableVal, PlusCatalogue.trF, hK, hYq]
      have hT2s : (Cat.transV Yr M).src = Yr ++ [(M, false)] := by simp [PlusCatalogue.transV, tableVal]
      have hT2t : (Cat.transV Yr M).tgt = (K, false) :: Yr := by
        simp [PlusCatalogue.transV, tableVal, hKt]
      have step1 : NVal.EqOn dimE (bendChainV Cat dimE ws (q :: rest) M)
          (NVal.comp dimE (NVal.tensor (currentBendV dimE (Cat.transV Yq K) Yq (Cat.trF ws (q :: rest) M) K)
              (NVal.idOn Yr)) (NVal.tensor (NVal.idOn Yq) (currentBendV dimE (Cat.transV Yr M) Yr K M))) := by
        simp only [bendChainV]
        refine NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) ih) ?_
        simp [NVal.tensor, NVal.idOn, currentBendV_tgt, bendChainV_src, ← hK]
      have step2 := currentBendV_comp_eqOn dimE (Cat.transV Yq K) (Cat.transV Yr M) Yq Yr _ K M hT1s hT1t hT2s hT2t
      have hold' : ∀ a ∈ Yq ++ Yr, a.1 ∈ Cat.oldNames := fun a ha => hold a (by rw [pws_cons]; exact ha)
      have eT := F.transV_append Yq Yr M hold' hM
      rw [← hKt] at eT
      have hTs : (Cat.transV (Yq ++ Yr) M).src = (Yq ++ Yr) ++ [(M, false)] := by
        simp [PlusCatalogue.transV, tableVal]
      have hTt : (Cat.transV (Yq ++ Yr) M).tgt = (Cat.trF ws (q :: rest) M, false) :: (Yq ++ Yr) := by
        simp [PlusCatalogue.transV, tableVal, PlusCatalogue.trF, F.trW_append, hYq, ← hKt, hK]
      have step3 := currentBendV_congr eT hTs hTt
      rw [pws_cons]
      exact step1.trans (step2.trans step3.symm)

end SymPlGH.Paper.Section14Record
