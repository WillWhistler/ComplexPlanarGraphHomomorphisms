module

public import SymPlGH.Paper.Section14RecordKitPlane
public import SymPlGH.Decision.Even.Open.WhiteLaws
public import SymPlGH.Even.Direct.EntranceVacuumCoupons

/-!
# The base vectors of the kit at the matrix of the datum: the laws of the white moves

The base vectors of the wire system of Lemma 14.13 at the matrix of the datum are the vacua of the banks of the table.
Each of them is one wire type of the kit (`KitBanks`): a wire type whose string is the dual of the current of a vacuum,
with the vacuum as its base vector (`KitBanks.vac`), and with the readout of the side on the dual of that wire type
that (B2) provides. The maps of the system (`genMap`) are the complex multiples of the realisable maps of the table
commuting with the passages of both colours, read on the expansions.

`whiteLaws` proves what the unshaded moves read: (B4) with one term, every box is `J(β_{N'} ⊗ β_N)` for a map `J` of
the system (Lemma 14.34(a), `oldNF_one`); the base vectors pass the colour of the other side (`vacOpposite`) and are
boxes (B3, `vacPlane`); the emitted vectors are boxes (B5, `emissionPlane`, `emissionPlaneR`); and (B2), the readout
on the dual of a displacement wire (`foldedEmission`).

Lemmas 14.13, 14.34 and Theorem 14.10, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

/-! ## Naturality through a ring homomorphism -/

section Map

variable {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')

theorem isNaturalMap_map {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {U V : Word} {f : List ℕ → List ℕ → K}
    (nat : IsNaturalMap dim n h U V f) : IsNaturalMap dim n (mapBlocks φ h) U V fun y x => φ (f y x) := by
  intro i j hi hj y' x vy vx
  have e := congrArg φ (nat i j hi hj y' x vy vx)
  simp only [map_sumOver, map_mul, map_wordBlock] at e
  exact e

theorem isNaturalState_map {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {W : Word} {t : List ℕ → K}
    (nat : IsNaturalState dim n h W t) : IsNaturalState dim n (mapBlocks φ h) W fun y => φ (t y) := by
  intro i j hi hj y' vy
  have e := congrArg φ (nat i j hi hj y' vy)
  simp only [map_sumOver, map_mul, map_wordBlock, apply_ite φ, map_zero] at e
  exact e

end Map

theorem pathChain_append_one' (lp : ℕ → ℕ × ℕ) {U W : Word} (hU : PathChain lp 1 U) (hW : PathChain lp 1 W) :
    PathChain lp 1 (U ++ W) := by
  rw [pathChain_iff_pathSpan] at hU hW ⊢
  exact (pathSpan_append lp 1 U W 1).mpr ⟨1, hU, hW⟩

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

/-- The expansion of every string of wire types is based at the source one. -/
theorem expandW_based (B : KitBlocks X) : ∀ C : Word, PathChain (routeLetters X).letterPath 1 (expandW B.wl C)
  | [] => rfl
  | (b, o) :: C => by
      refine pathChain_append_one' _ ?_ (expandW_based B C)
      cases o
      · exact B.based b
      · exact pathChain_dualWord _ _ (B.based b)

/-- **The base vectors of the kit** (Lemma 14.13, (B2) and (B3)): for each side the wire types whose string is the
dual of the current of a vacuum of the bank of that side (`vacOf b`), every vacuum having one; and for each such wire
type a listed readout of its side on its dual, the readout of the table at the inverse current. -/
structure KitBanks (B : KitBlocks X) where
  banks : Bool → List ℕ
  vacOf : ℕ → ℕ
  bankVac : ∀ s, ∀ b ∈ banks s, vacOf b ∈ (𝕋).vacua s
  bankWord : ∀ s, ∀ b ∈ banks s, B.wl b = [((routeExtraction X).vacLetter (vacOf b), true)]
  bankAll : ∀ s, ∀ ω ∈ (𝕋).vacua s, ∃ b ∈ banks s, vacOf b = ω
  fold : ∀ s, ∀ b ∈ banks s, ∃ d ∈ B.decs s, B.block s d = b ∧ B.label s d = (routeExtraction X).vacDecoder (vacOf b)

variable {B : KitBlocks X}

/-- The currents of the banks: the wire types of the vacua of the side, in their own orientation. -/
def KitBanks.bank (V : KitBanks B) (s : Bool) (N : Letter) : Prop := N.2 = false ∧ N.1 ∈ V.banks s

/-- The base vector of a wire type of a bank, at an index of the wire type. -/
def KitBanks.vac (V : KitBanks B) (N : Letter) (a : ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding ((𝕋).old.coupon (V.vacOf N.1) [] (B.wl N.1)
    (unflat (dimsOf (routeLetters X).dim (B.wl N.1)) a) [])

/-- **The maps of the system** (Lemma 14.13, Step 7) between strings of wire types: the complex multiples of the
realisable maps of the table between the expansions that commute with the passages of both colours. -/
def genMap (B : KitBlocks X) (U V : Word) (J : List ℕ → List ℕ → ℂ) : Prop :=
  ∃ (a : ℂ) (M : List ℕ → List ℕ → (routeLetters X).K.K), IsSystemMap X (expandW B.wl U) (expandW B.wl V) M ∧
    ∀ y x, Valid (kit B).dim V y → Valid (kit B).dim U x →
      J y x = a * (routeLetters X).K.complexEmbedding
        (M (expandI (routeLetters X).dim B.wl V y) (expandI (routeLetters X).dim B.wl U x))

/-! ## Strings of bank wire types -/

/-- A string of wire types of the banks, in their own orientation. -/
def KitBanks.BankWord (V : KitBanks B) (W : Word) : Prop := ∀ N ∈ W, N.2 = false ∧ ∃ s, N.1 ∈ V.banks s

theorem unflat_single (d a : ℕ) : unflat [d] a = [a] := by
  simp [unflat]

theorem KitBanks.expandW_bank (V : KitBanks B) : ∀ {W : Word}, V.BankWord W →
    expandW B.wl W = baseWord X (W.map fun N => V.vacOf N.1)
  | [], _ => rfl
  | N :: W, h => by
      obtain ⟨hN, s, hb⟩ := h N List.mem_cons_self
      obtain ⟨b, o⟩ := N
      simp only at hN
      subst hN
      simp only [expandW, wholeWord, Bool.false_eq_true, ↓reduceIte, List.map_cons, baseWord]
      rw [V.bankWord s b hb, V.expandW_bank fun N hN => h N (List.mem_cons_of_mem _ hN)]
      rfl

theorem KitBanks.expandI_bank (V : KitBanks B) : ∀ {W : Word} {A : List ℕ}, V.BankWord W →
    Valid (kit B).dim W A → expandI (routeLetters X).dim B.wl W A = A
  | [], [], _, _ => rfl
  | N :: W, a :: A, h, .cons _ vA => by
      obtain ⟨hN, s, hb⟩ := h N List.mem_cons_self
      obtain ⟨b, o⟩ := N
      simp only at hN
      subst hN
      simp only [expandI, wholeIdx, Bool.false_eq_true, ↓reduceIte]
      rw [V.bankWord s b hb, V.expandI_bank (fun N hN => h N (List.mem_cons_of_mem _ hN)) vA]
      simp [dimsOf, unflat_single]

theorem KitBanks.vacProd_bank (V : KitBanks B) : ∀ {W : Word} {A : List ℕ}, V.BankWord W →
    Valid (kit B).dim W A →
      vacProd V.vac W A = (routeLetters X).K.complexEmbedding (baseState X (W.map fun N => V.vacOf N.1) A)
  | [], [], _, _ => by simp [vacProd, baseState]
  | N :: W, a :: A, h, .cons _ vA => by
      obtain ⟨hN, s, hb⟩ := h N List.mem_cons_self
      simp only [vacProd, List.map_cons, baseState, map_mul]
      rw [V.vacProd_bank (fun N hN => h N (List.mem_cons_of_mem _ hN)) vA]
      congr 1
      simp only [KitBanks.vac]
      rw [V.bankWord s N.1 hb]
      simp [dimsOf, unflat_single]

/-- A sum over the indices of a string of bank wire types is the sum over the string of their base vectors. -/
theorem KitBanks.sumOver_bank (V : KitBanks B) {W : Word} (h : V.BankWord W) (g : List ℕ → ℂ) :
    sumOver (kit B).dim W g = sumOver (routeLetters X).dim (baseWord X (W.map fun N => V.vacOf N.1)) g := by
  rw [← V.expandW_bank h, ← sumOver_whole (M := ℂ) (dimE := (routeLetters X).dim) (wl := B.wl) W g]
  exact sumOver_congr (kit B).dim W fun A vA => by rw [V.expandI_bank h vA]

/-! ## (B4) with one term -/

/-- **(B4) with one term** (Lemma 14.34(a)): every box of the kit on a string of wire types is one term
`J(β_{N'} ⊗ β_N)`, with base vectors of both sides and a map `J` of the system. -/
theorem oldNF_one (V : KitBanks B) {Y : Word} {t : List ℕ → ℂ} (h : (plane B).mem Y t) :
    ∃ τ : NFTerm, (∀ y, Valid (kit B).dim Y y → t y = τ.state (kit B).dim V.vac y) ∧
      (∀ M ∈ τ.B, V.bank true M) ∧ (∀ M ∈ τ.A, V.bank false M) ∧ genMap B τ.word Y τ.J ∧
        ∀ sh, IsNaturalMap (kit B).dim (kit B).q ((kit B).pass sh) τ.word Y τ.J := by
  obtain ⟨c₀, t₀, ⟨ψ, hψ, ht₀⟩, et⟩ := h
  obtain ⟨ωR, hR, ωL, hL, J, hJ, c, -, val⟩ :=
    realisable_baseVectorForm (expandW_old B Y) (expandW_based B Y) hψ
  obtain ⟨bR, hbR, rfl⟩ := V.bankAll true ωR hR
  obtain ⟨bL, hbL, rfl⟩ := V.bankAll false ωL hL
  set Wd : Word := [(bR, false), (bL, false)] with hWd
  have bw : V.BankWord Wd := by
    intro N hN
    simp only [hWd, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl
    · exact ⟨rfl, true, hbR⟩
    · exact ⟨rfl, false, hbL⟩
  have eW : expandW B.wl Wd = baseWord X [V.vacOf bR, V.vacOf bL] := V.expandW_bank bw
  let κ := (routeLetters X).K.complexEmbedding
  refine ⟨⟨some (bR, false), some (bL, false), fun y x => c₀ * κ c *
      κ (J (expandI (routeLetters X).dim B.wl Y y) (expandI (routeLetters X).dim B.wl Wd x))⟩,
    fun y vy => ?_, ?_, ?_, ?_, fun sh => ?_⟩
  · show t y = sumOver (kit B).dim Wd (fun x => (c₀ * κ c *
      κ (J (expandI (routeLetters X).dim B.wl Y y) (expandI (routeLetters X).dim B.wl Wd x))) * vacProd V.vac Wd x)
    have e1 : ∀ x, Valid (kit B).dim Wd x →
        c₀ * κ c * κ (J (expandI (routeLetters X).dim B.wl Y y) (expandI (routeLetters X).dim B.wl Wd x)) *
          vacProd V.vac Wd x =
        c₀ * κ c * κ (J (expandI (routeLetters X).dim B.wl Y y) x * baseState X [V.vacOf bR, V.vacOf bL] x) := by
      intro x vx
      rw [V.expandI_bank bw vx, V.vacProd_bank bw vx, map_mul]
      simp only [Wd, List.map_cons, List.map_nil]
      ring
    rw [sumOver_congr _ _ e1, sumOver_mul_left, V.sumOver_bank bw, et y vy, ht₀ y vy, val (expandI (routeLetters X).dim B.wl Y y) (valid_expandI vy),
      map_mul, map_sumOver, mul_assoc]
    rfl
  · intro M hM; simp only [Option.mem_def, Option.some.injEq] at hM; subst hM; exact ⟨rfl, hbR⟩
  · intro M hM; simp only [Option.mem_def, Option.some.injEq] at hM; subst hM; exact ⟨rfl, hbL⟩
  · refine ⟨c₀ * κ c, J, ?_, fun y x _ _ => by simp only [mul_assoc]; rfl⟩
    show IsSystemMap X (expandW B.wl Wd) (expandW B.wl Y) J
    rw [eW]; exact hJ
  · have nat := isNaturalMap_whole (dimE := (routeLetters X).dim) (wl := B.wl) (n := q)
      (tableBlocksC (routeLetters X) sh) (fun c x hx j i u v => mate_C (routeLetters X) sh x (B.old c x hx) j i u v)
      Wd Y _ (isNaturalMap_map κ (eW ▸ hJ.2 sh))
    exact nfNatural_smul nat (c₀ * κ c)

/-! ## The base vectors -/

theorem KitBanks.expandW_one (V : KitBanks B) {s : Bool} {b : ℕ} (hb : b ∈ V.banks s) :
    expandW B.wl [(b, false)] = [((routeExtraction X).vacLetter (V.vacOf b), true)] := by
  simp [expandW, wholeWord, V.bankWord s b hb]

/-- **The base vectors pass the colour of the other side** (Lemma 14.13, (B1)). -/
theorem vacOpposite (V : KitBanks B) : VacOpposite (kit B) V.bank V.vac := by
  rintro s ⟨b, o⟩ ⟨ho, hb⟩
  simp only at ho hb
  subst ho
  have hω := V.bankVac s b hb
  have nat := (𝕋).vacuumNatural s (V.vacOf b) hω (expandW B.wl [(b, false)]) (expandW_old B _)
  have nat' := isNaturalState_whole (dimE := (routeLetters X).dim) (wl := B.wl) (n := q)
    (tableBlocksC (routeLetters X) (!s)) (fun c x hx j i u v => mate_C (routeLetters X) (!s) x (B.old c x hx) j i u v)
    [(b, false)] _ (isNaturalState_map (routeLetters X).K.complexEmbedding nat)
  refine IsNaturalState.congr_valid (fun y vy => ?_) nat'
  obtain ⟨y₀, rfl, _⟩ := valid_single vy
  simp [expandI, expandW, wholeIdx, wholeWord, KitBanks.vac]

/-- **The base vectors are boxes** (Lemma 14.13, (B3)). -/
theorem vacPlane (V : KitBanks B) : VacPlane V.bank V.vac (plane B) := by
  rintro s ⟨b, o⟩ ⟨ho, hb⟩
  simp only at ho hb
  subst ho
  have hω := V.bankVac s b hb
  refine ⟨1, vacState V.vac (b, false), ⟨fun y => (𝕋).old.coupon (V.vacOf b) []
    [((routeExtraction X).vacLetter (V.vacOf b), true)] y [],
    planeMem_cast (B := B) (isRealisable_baseVector s hω) (V.expandW_one hb).symm, fun A vA => ?_⟩,
    fun _ _ => (one_mul _).symm⟩
  obtain ⟨a, rfl, _⟩ := valid_single vA
  simp [vacState, KitBanks.vac, expandI, wholeIdx, V.bankWord s b hb, dimsOf, unflat_single]

/-- **(B2) The readout on the dual of a displacement wire**: for every base vector of a side there is a listed
readout of that side on the dual of its wire type such that, at every colour `x`, the diagonal block `P_xx` of the
passage applied to the base vector is a nonzero constant times the readout at `x`. -/
theorem foldedEmission (V : KitBanks B) : FoldedEmission (kit B) V.bank V.vac B.decs := by
  rintro s ⟨b, o⟩ ⟨ho, hb⟩
  simp only at ho hb
  subst ho
  have hω := V.bankVac s b hb
  obtain ⟨d, hd, hblk, hlab⟩ := V.fold s b hb
  refine ⟨d, hd, by simp [kit, hblk], (routeLetters X).K.complexEmbedding ((routeExtraction X).vacScale (V.vacOf b)),
    fun h => Units.ne_zero _ ((map_eq_zero_iff _ (routeLetters X).K.complexEmbedding.injective).1 h),
    fun x hx a ha => ?_⟩
  have hw := V.bankWord s b hb
  have ha' : a < (𝕋).old.dim ((routeExtraction X).vacLetter (V.vacOf b)) := by
    have : a < (dimsOf (routeLetters X).dim (B.wl b)).prod := ha
    rw [hw] at this
    simp only [dimsOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    exact this
  have fold := (routeExtraction X).vacuumFold s (V.vacOf b) hω x hx a ha'
  have lhs : ∑ a' : Fin ((kit B).dim (b, false).1), (kit B).pass s (b, false) x x a a'.val * V.vac (b, false) a'.val =
      (routeLetters X).K.complexEmbedding (sumOver (routeLetters X).dim (B.wl b) fun z =>
        wordBlock (𝕋).q ((routeLetters X).pass s) (B.wl b) x x (unflat (dimsOf (routeLetters X).dim (B.wl b)) a) z *
          (𝕋).old.coupon (V.vacOf b) [] (B.wl b) z []) := by
    rw [map_sumOver, ← sum_whole_eq_sumOver (dimE := (routeLetters X).dim) (wl := B.wl) b]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [kit, wholeBlocks, Bool.false_eq_true, ↓reduceIte, KitBanks.vac, map_mul, map_wordBlock]
    rfl
  rw [lhs, decEntry_eq, hblk, hlab]
  simp only [List.headD_cons]
  rw [hw]
  simp only [dimsOf, List.map_cons, List.map_nil, unflat_single, List.singleton_append]
  rw [← map_mul, ← fold]
  have e : ∀ a'' : ℕ, wordBlock (𝕋).q ((routeLetters X).pass s) [((routeExtraction X).vacLetter (V.vacOf b), true)]
      x x [a] [a''] = (routeLetters X).pass s ((routeExtraction X).vacLetter (V.vacOf b), true) x x a a'' :=
    fun a'' => wordBlock_single (𝕋).q _ _ hx _ _ _
  simp only [sumOver, e]
  rfl

/-! ## (B5): the emitted vectors -/

/-- The vacua of an optional bank wire type. -/
def KitBanks.vacs (V : KitBanks B) (o : Option Letter) : Option ℕ := o.map fun N => V.vacOf N.1

theorem KitBanks.vacs_toList (V : KitBanks B) (o : Option Letter) :
    (V.vacs o).toList = o.toList.map fun N => V.vacOf N.1 := by
  cases o <;> rfl

theorem KitBanks.vacs_mem (V : KitBanks B) {s : Bool} {o : Option Letter} (h : ∀ M ∈ o, V.bank s M) :
    ∀ ω ∈ V.vacs o, ω ∈ (𝕋).vacua s := by
  intro ω hω
  cases o with
  | none => exact absurd hω (by simp [KitBanks.vacs])
  | some N =>
      simp only [KitBanks.vacs, Option.map_some, Option.mem_def, Option.some.injEq] at hω
      subst hω
      exact V.bankVac s N.1 (h N rfl).2

theorem KitBanks.bankWord_opt (V : KitBanks B) {s : Bool} {o : Option Letter} (h : ∀ M ∈ o, V.bank s M) :
    V.BankWord o.toList := by
  intro N hN
  have hN' : N ∈ o := by cases o <;> simp_all
  exact ⟨(h N hN').1, s, (h N hN').2⟩

theorem KitBanks.bankWord_append (V : KitBanks B) {U W : Word} (hU : V.BankWord U) (hW : V.BankWord W) :
    V.BankWord (U ++ W) := fun N hN => (List.mem_append.1 hN).elim (hU N) (hW N)

/-- A sum of a map against the base vectors of a string of bank wire types, read in `ℂ`. -/
theorem KitBanks.sum_vacProd (V : KitBanks B) {W : Word} (hW : V.BankWord W) (F : List ℕ → (routeLetters X).K.K) :
    sumOver (kit B).dim W (fun b => (routeLetters X).K.complexEmbedding (F b) * vacProd V.vac W b) =
      (routeLetters X).K.complexEmbedding (sumOver (routeLetters X).dim (baseWord X (W.map fun N => V.vacOf N.1))
        fun b => F b * baseState X (W.map fun N => V.vacOf N.1) b) := by
  rw [sumOver_congr (kit B).dim W fun b vb => by rw [V.vacProd_bank hW vb, ← map_mul], V.sumOver_bank hW,
    map_sumOver]

theorem expandI_single_dual (B : KitBlocks X) {b n : ℕ} (hw : (B.wl b).length = 1) :
    expandI (routeLetters X).dim B.wl [(b, true)] [n] = [n] := by
  obtain ⟨x, hx⟩ : ∃ x, B.wl b = [x] := by
    match h : B.wl b, hw with
    | [x], _ => exact ⟨x, rfl⟩
  simp [expandI, wholeIdx, hx, dimsOf, unflat_single]

/-- **The vectors of a map of the system applied to the base vectors of one side** are boxes. -/
theorem emitted_none (V : KitBanks B) {s : Bool} {Y : Word} {o : Option Letter} (ho : ∀ M ∈ o, V.bank s M)
    {J : List ℕ → List ℕ → ℂ} (hJ : genMap B o.toList Y J) (c : ℂ) :
    (plane B).mem Y fun l => c * sumOver (kit B).dim o.toList fun b => J l b * vacProd V.vac o.toList b := by
  obtain ⟨a, M, hM, eJ⟩ := hJ
  have bw := V.bankWord_opt ho
  have eW : expandW B.wl o.toList = baseWord X (V.vacs o).toList := by rw [V.expandW_bank bw, V.vacs_toList]
  have hU : ∀ x ∈ baseWord X (V.vacs o).toList, x.1 ∈ (𝕋).oldLetters := eW ▸ expandW_old B _
  have real := IsRealisable.apply hU (eW ▸ hM.1) (isRealisable_baseState s (V.vacs o) (V.vacs_mem ho))
  refine ⟨c * a, _, ⟨_, real, fun A _ => rfl⟩, fun l vl => ?_⟩
  beta_reduce
  have e : ∀ b, Valid (kit B).dim o.toList b → J l b * vacProd V.vac o.toList b =
      a * ((routeLetters X).K.complexEmbedding (M (expandI (routeLetters X).dim B.wl Y l) b) *
        vacProd V.vac o.toList b) := by
    intro b vb
    rw [eJ l b vl vb, V.expandI_bank bw vb]
    ring
  rw [sumOver_congr _ _ e, sumOver_mul_left, V.sum_vacProd bw, ← V.vacs_toList, mul_assoc]
  rfl

/-- **(B5) The first emitted vectors are boxes** (Theorem 14.10, the unshaded doubled leaf at a hub of the side `L`). -/
theorem emissionPlane (V : KitBanks B) :
    EmissionPlane (kit B).dim V.bank V.vac (genMap B) (plane B) := by
  rintro Y ⟨oB, oA, J⟩ hJ hB hA c
  cases oA with
  | none =>
      have e := emitted_none V hB (J := fun y b => J y (b ++ []))
        (by
          obtain ⟨a, M, hM, eJ⟩ := hJ
          refine ⟨a, M, by simpa [NFTerm.word] using hM, fun y x vy vx => ?_⟩
          show J y (x ++ []) = _
          rw [List.append_nil]
          exact (eJ y x vy (by simpa [NFTerm.word] using vx)).trans (by simp [NFTerm.word]))
        c
      refine (plane B).ext ((plane B).cast e (by simp)) fun l vl => ?_
      have vl' : Valid (kit B).dim Y l := by simpa using vl
      simp only [emittedState, List.take_of_length_le (le_of_eq (valid_length vl')),
        List.drop_of_length_le (le_of_eq (valid_length vl'))]
  | some N =>
      obtain ⟨hN2, hbL⟩ := hA N rfl
      obtain ⟨bL, o⟩ := N
      simp only at hN2
      subst hN2
      have hω := V.bankVac false bL hbL
      obtain ⟨a, M, hM, eJ⟩ := hJ
      have bwB := V.bankWord_opt hB
      have bw : V.BankWord (oB.toList ++ [(bL, false)]) :=
        V.bankWord_append bwB fun N hN => by simp at hN; subst hN; exact ⟨rfl, false, hbL⟩
      have eW : expandW B.wl (oB.toList ++ [(bL, false)]) = baseWord X ((V.vacs oB).toList ++ [V.vacOf bL]) := by
        rw [V.expandW_bank bw, List.map_append, V.vacs_toList]; rfl
      have hM' : IsSystemMap X (baseWord X ((V.vacs oB).toList ++ [V.vacOf bL])) (expandW B.wl Y) M := eW ▸ hM
      have real := isRealisable_emitted (expandW_old B Y) (V.vacs oB) (V.vacs_mem hB) hω M hM' 1
      have eY : expandW B.wl (Y ++ [(bL, true)]) =
          expandW B.wl Y ++ WordNode.dualWord [((routeExtraction X).vacLetter (V.vacOf bL), true)] := by
        rw [expandW_append]
        simp [expandW, wholeWord, V.bankWord false bL hbL]
      refine ⟨c * a, _, ⟨_, planeMem_cast (B := B) real eY.symm, fun A _ => rfl⟩, fun l vl => ?_⟩
      simp only [Option.toList_some, List.map_cons, List.map_nil, Bool.not_false] at vl ⊢
      have v₁ := vl.take_append
      have v₂ := vl.drop_append
      obtain ⟨n, hn, -⟩ := valid_single v₂
      have hlen1 : (B.wl bL).length = 1 := by rw [V.bankWord false bL hbL]; rfl
      have le := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) v₁
      simp only [emittedState]
      rw [expandI_append_valid vl, hn, expandI_single_dual B hlen1, List.take_left' le, List.drop_left' le,
        List.reverse_singleton, one_mul]
      have e : ∀ b, Valid (kit B).dim oB.toList b →
          J (l.take Y.length) (b ++ [n]) * vacProd V.vac oB.toList b =
            a * ((routeLetters X).K.complexEmbedding
              (M (expandI (routeLetters X).dim B.wl Y (l.take Y.length)) (b ++ [n])) * vacProd V.vac oB.toList b) := by
        intro b vb
        have vbn : Valid (kit B).dim (oB.toList ++ [(bL, false)]) (b ++ [n]) := by
          refine List.rel_append vb (List.Forall₂.cons ?_ List.Forall₂.nil)
          rw [hn] at v₂
          cases v₂ with
          | cons h _ => exact h
        rw [show J (l.take Y.length) (b ++ [n]) = _ from eJ _ _ v₁ vbn]
        simp only [NFTerm.word, Option.toList_some]
        rw [V.expandI_bank bw vbn]
        ring
      rw [sumOver_congr _ _ e, sumOver_mul_left, V.sum_vacProd bwB, ← V.vacs_toList, mul_assoc]
      rfl

/-- **(B5) The second emitted vectors are boxes** (Theorem 14.10, the unshaded doubled leaf at a hub of the side
`R`). -/
theorem emissionPlaneR (V : KitBanks B) :
    EmissionPlaneR (kit B).dim V.bank V.vac (genMap B) (plane B) := by
  rintro Y ⟨oB, oA, J⟩ hJ hB hA c
  cases oB with
  | none =>
      have e := emitted_none V hA (J := fun y b => J y ([] ++ b))
        (by
          obtain ⟨a, M, hM, eJ⟩ := hJ
          refine ⟨a, M, by simpa [NFTerm.word] using hM, fun y x vy vx => ?_⟩
          exact (eJ y x vy (by simpa [NFTerm.word] using vx)).trans (by simp [NFTerm.word]))
        c
      refine (plane B).ext ((plane B).cast e (by simp)) fun l vl => ?_
      have vl' : Valid (kit B).dim Y l := by simpa using vl
      simp only [emittedStateR, List.take_of_length_le (le_of_eq (valid_length vl')),
        List.drop_of_length_le (le_of_eq (valid_length vl'))]
  | some N =>
      obtain ⟨hN2, hbR⟩ := hB N rfl
      obtain ⟨bR, o⟩ := N
      simp only at hN2
      subst hN2
      have hω := V.bankVac true bR hbR
      obtain ⟨a, M, hM, eJ⟩ := hJ
      have bwA := V.bankWord_opt hA
      have bw : V.BankWord ([(bR, false)] ++ oA.toList) :=
        V.bankWord_append (fun N hN => by simp at hN; subst hN; exact ⟨rfl, true, hbR⟩) bwA
      have eW : expandW B.wl ([(bR, false)] ++ oA.toList) = baseWord X ([V.vacOf bR] ++ (V.vacs oA).toList) := by
        rw [V.expandW_bank bw, List.map_append, V.vacs_toList]; rfl
      have hM' : IsSystemMap X (baseWord X ([V.vacOf bR] ++ (V.vacs oA).toList)) (expandW B.wl Y) M := eW ▸ hM
      have real := isRealisable_emittedRight (expandW_old B Y) hω (V.vacs oA) (V.vacs_mem hA) M hM' 1
      have eY : expandW B.wl (Y ++ [(bR, true)]) =
          expandW B.wl Y ++ WordNode.dualWord [((routeExtraction X).vacLetter (V.vacOf bR), true)] := by
        rw [expandW_append]
        simp [expandW, wholeWord, V.bankWord true bR hbR]
      refine ⟨c * a, _, ⟨_, planeMem_cast (B := B) real eY.symm, fun A _ => rfl⟩, fun l vl => ?_⟩
      simp only [Option.toList_some, List.map_cons, List.map_nil, Bool.not_false] at vl ⊢
      have v₁ := vl.take_append
      have v₂ := vl.drop_append
      obtain ⟨n, hn, -⟩ := valid_single v₂
      have hlen1 : (B.wl bR).length = 1 := by rw [V.bankWord true bR hbR]; rfl
      have le := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) v₁
      simp only [emittedStateR]
      rw [expandI_append_valid vl, hn, expandI_single_dual B hlen1, List.take_left' le, List.drop_left' le,
        List.reverse_singleton, one_mul]
      have e : ∀ b, Valid (kit B).dim oA.toList b →
          J (l.take Y.length) ([n] ++ b) * vacProd V.vac oA.toList b =
            a * ((routeLetters X).K.complexEmbedding
              (M (expandI (routeLetters X).dim B.wl Y (l.take Y.length)) ([n] ++ b)) * vacProd V.vac oA.toList b) := by
        intro b vb
        have vbn : Valid (kit B).dim ([(bR, false)] ++ oA.toList) ([n] ++ b) := by
          refine List.rel_append (List.Forall₂.cons ?_ List.Forall₂.nil) vb
          rw [hn] at v₂
          cases v₂ with
          | cons h _ => exact h
        rw [show J (l.take Y.length) ([n] ++ b) = _ from eJ _ _ v₁ vbn]
        simp only [NFTerm.word, Option.toList_some]
        rw [V.expandI_bank bw vbn]
        ring
      rw [sumOver_congr _ _ e, sumOver_mul_left, V.sum_vacProd bwA, ← V.vacs_toList, mul_assoc]
      rfl

/-! ## The laws of the white moves -/

/-- **What the unshaded moves read of the boxes** at the matrix of the datum: (B4) with one term, the base vectors
passing the other colour and being boxes, the emitted vectors being boxes, and (B2). -/
theorem whiteLaws (V : KitBanks B) : WhiteLaws (kit B) B.decs (plane B) V.bank V.vac (genMap B) where
  nf Y t h := by
    obtain ⟨τ, val, hB, hA, hG, hN⟩ := oldNF_one V h
    exact ⟨[τ], fun y vy => by simpa using val y vy, fun τ' hτ' => by
      rw [List.mem_singleton.1 hτ']; exact ⟨hB, hA, hG, hN⟩⟩
  vacOpp := vacOpposite V
  vacPlane := vacPlane V
  emitL := emissionPlane V
  emitR := emissionPlaneR V
  fold := foldedEmission V

end Route

end SymPlGH.Paper.Section14RecordKit
