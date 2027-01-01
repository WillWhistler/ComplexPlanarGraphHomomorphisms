module

public import SymPlGH.Hardness.Sorted.PumpBlockLib
public import SymPlGH.Hardness.Sorted.FrameClassify
public import SymPlGH.Hardness.Ordinary.DrawnFrameAccess

/-!
# (Section 28): access of the tied-free binaries of the pump palette

See Section 28. Let
the atoms of a palette, their mirrors and `eq3` be drawn atoms of the data
of a drawn palette whose physical labels have access to the host. Every
tied-free binary `A` of the palette is drawn in the block library
(`genPal_drawn`), so on the colours of the root block it is the
`κ`-blow-up of a block-local physical value of a plane template carrying
charge zero (`exists_blockTemplate_of_frameActual`). Finitely many such
templates are paid as neutral labels over the physical labels; restricting
to the root block (Lemma 31.6) and compressing along the cube colour with
the label tie as blow-up identity gives the plane graphs over the tied-free
binaries themselves (`paletteAccess_frameActual_of_atomData`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.Hardness.Ordinary SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.PumpCtor SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.FiniteLanguageAliases SymPlGH.IsingProbes
open PlanarHom.Complexity.MixedCode SymPlGH.MixedRootedClass
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal' : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal') (ha : P.a ≠ 0)
  (cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
    P.M P.labelTieLabel x y = 0)
  (pal : ℕ → Set (Cycles.Tensor e))
  (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → Nonempty (P.Atom n f))
  (mirrors : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → Nonempty (P.Atom n (mirrorT f)))
  (equality : Nonempty (P.Atom 3 eq3))

include atoms mirrors equality in
/-- **A tied-free binary is a blow-up of a plane block-local template** on
the colours of the root block. -/
theorem exists_blockTemplate_of_frameActual {A : Matrix (Cube e) (Cube e) F.K}
    (hA : A ∈ PumpOne.frameActual F pal) :
    ∃ (T : Template) (ht : T.code.Valid P.b 0) (hb : T.boundary = 2) (c : F.K)
      (Tp : (Fin 2 → Fin (P.l + P.r)) → F.K),
      TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧ CarriesU T hb ht (fun _ => 0) 0 ∧
      templateInteraction T P.M Fin.elim0 = Matrix.of (fun x y => Tp ![x, y]) ∧
      (P.blockSetting ha cupOff).BlockLocal Tp ∧
      ∀ x y, P.rowBlock x = some P.l₀ → P.rowBlock y = some P.l₀ →
        A (P.cubeOf x) (P.cubeOf y) = c * Tp ![x, y] := by
  let Bs := P.blockSetting ha cupOff
  obtain ⟨f, hf, hc⟩ := hA
  obtain ⟨c₀, Tv, hT, read⟩ := genPal_drawn (Lib := Bs.blockLib) (coeffField F) (fun z hz => hz) pal
    (by convert Bs.cup_mem_blockLib using 2 with p; unfold cupTensor; congr) (fun hf => drawn_of_atom P ha cupOff (atoms hf).some)
    (fun hf => drawn_of_atom P ha cupOff (mirrors hf).some)
    (drawn_of_atom P ha cupOff equality.some) hf
  obtain ⟨cT, Tp, hTp, loc, faith⟩ := hT
  obtain ⟨T, ht, hb, plane, carries, value⟩ := exists_template_of_balancedTwo Bs.M (fun _ => 0) hTp
  refine ⟨T, ht, hb, c₀ * cT, Tp, plane, carries, value, loc, fun x y hx hy => ?_⟩
  apply F.complexEmbedding.injective
  have entry := (hc [P.cubeOf x, P.cubeOf y]).1 rfl
  simp only [binCoord, List.length_cons, List.length_nil, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ] at entry
  rw [← entry]
  have h1 := read ![P.cubeOf x, P.cubeOf y]
  have h2 := faith ![x, y] (fun p => by fin_cases p; exacts [hx, hy])
  have e2 : (Bs.κ ∘ ![x, y]) = ![P.cubeOf x, P.cubeOf y] := by
    funext p; fin_cases p <;> rfl
  rw [e2] at h2
  rw [h2] at h1
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one] at h1
  rw [h1, map_mul, map_mul, map_mul, mul_assoc]

/-- Appending two zero charge families gives the zero family. -/
theorem appendFamily_zero_charge (m n : ℕ) :
    appendFamily (fun _ : Fin m => (0 : ℤ)) (fun _ : Fin n => (0 : ℤ)) = fun _ => 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Each cube label has `a · w` colours in the root block. -/
theorem card_rootBlock (z : Cube e) :
    Nat.card {x : {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀} // P.cubeOf x.1 = z} =
      P.a * P.w P.tag₀ := by
  calc Nat.card {x : {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀} // P.cubeOf x.1 = z}
      = Nat.card {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀ ∧ P.cubeOf x = z} :=
        Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => P.blockOf x = .inl P.l₀)
          (fun x => P.cubeOf x = z))
    _ = Nat.card {x : Fin (P.l + P.r) // P.rowBlock x = some P.l₀ ∧ P.cubeOf x = z} := by
        simp only [P.blockOf_eq_inl_iff]
    _ = P.a * P.w P.tag₀ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        convert P.fibre z

include ha cupOff atoms mirrors equality in
/-- **Access of the plane graphs over finitely many tied-free binaries**
(Lemma 21.5) from the access of the physical labels of the data of a drawn
palette holding the atoms, their mirrors and `eq3`. -/
theorem paletteAccess_frameActual_of_atomData
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F P.M)
    {b : ℕ} (Ms : Fin b → CubeMatrix e F.K) (hMs : ∀ l, Ms l ∈ PumpOne.frameActual F pal) :
    PaletteAccess host F Ms (fun _ => 0) := by
  choose T ht hb c Tp plane carries value loc rd using fun l =>
    exists_blockTemplate_of_frameActual P ha cupOff pal atoms mirrors equality (hMs l)
  let Bs := P.blockSetting ha cupOff
  -- the templates paid as neutral labels
  have accU : BinaryPaletteAccessU host F P.M (fun _ => 0) := access
  obtain ⟨pay⟩ := exists_promisePaidNeutralTemplateFamily undirectedPromise F.planarHomBasis P.M
    (fun _ => 0) T ht hb c plane carries
  obtain ⟨q⟩ := accU
  let N : Fin b → Matrix (Fin (P.l + P.r)) (Fin (P.l + P.r)) F.K :=
    fun l => c l • templateInteraction (T l) P.M Fin.elim0
  have hN : ∀ l x y, N l x y = c l * Tp l ![x, y] := by
    intro l x y
    simp only [N, value, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  let M1 := appendFamily P.M N
  let ch1 := appendFamily (fun _ : Fin P.b => (0 : ℤ)) (fun _ : Fin b => (0 : ℤ))
  have acc1 : BinaryPaletteAccessU host F M1 ch1 := ⟨q.comp pay⟩
  -- the templates, the label tie and the identity
  let σ : Fin (b + 1 + 1) → Fin (P.b + b) :=
    Fin.snoc (Fin.snoc (fun l => Fin.natAdd P.b l) (Fin.castAdd b P.labelTieLabel))
      (Fin.castAdd b P.identityLabel)
  have acc2 := binaryPaletteAccessU_sub host F M1 ch1 σ acc1
  have hch : ∀ j, (ch1 ∘ σ) j = 0 := fun j => by
    simp only [ch1, appendFamily_zero_charge, Function.comp_apply]
  have hσl : ∀ l, M1 (σ (Fin.castSucc (Fin.castSucc l))) = N l := fun l => by
    simp only [σ, M1, Fin.snoc_castSucc, appendFamily_new]
  have hσt : M1 (σ (Fin.castSucc (Fin.last b))) = P.M P.labelTieLabel := by
    simp only [σ, M1, Fin.snoc_castSucc, Fin.snoc_last, appendFamily_old]
  have hσi : M1 (σ (Fin.last (b + 1))) = P.M P.identityLabel := by
    simp only [σ, M1, Fin.snoc_last, appendFamily_old]
  have vanish : ∀ j x y, P.blockOf x ≠ P.blockOf y → (M1 ∘ σ) j x y = 0 := by
    intro j x y hxy
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) j
    · rw [hσi, P.identity]
      exact ite_eq_right fun h => hxy (congrArg P.blockOf h)
    · rw [hσt]
      by_contra hne
      have hl := Bs.cup_local x y hne
      obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hl.2
      have hβ' : P.rowBlock y = some β := by
        rw [← show P.rowBlock x = P.rowBlock y from hl.1]; exact hβ
      exact hxy (((P.blockOf_eq_inl_iff x β).mpr hβ).trans ((P.blockOf_eq_inl_iff y β).mpr hβ').symm)
    · rw [hσl, hN]
      by_contra hne
      have hT := right_ne_zero_of_mul hne
      have hl := loc l _ hT 0 1
      have hx0 : P.rowBlock x ≠ none := hl.2
      obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hx0
      have hβ' : P.rowBlock y = some β := by
        rw [← show P.rowBlock x = P.rowBlock y from hl.1]; exact hβ
      exact hxy (((P.blockOf_eq_inl_iff x β).mpr hβ).trans ((P.blockOf_eq_inl_iff y β).mpr hβ').symm)
  have acc3 := binaryPaletteAccessU_block host F (M1 ∘ σ) (ch1 ∘ σ) acc2 P.blockOf vanish
    (Fin.last (b + 1)) (fun x y => by simp only [Function.comp_apply]; rw [hσi, P.identity]; congr)
    (hch _) (.inl P.l₀)
  have acc3' : BinaryPaletteAccessU host F
      (supportComponentTables (M1 ∘ σ) P.blockOf (.inl P.l₀)) (ch1 ∘ σ) := by
    convert acc3
  have acc4 := binaryPaletteAccessU_sub host F _ _ Fin.castSucc acc3'
  -- compression along the cube colour
  let κ : {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀} → Cube e := fun x => P.cubeOf x.1
  let M' : Fin (b + 1) → CubeMatrix e F.K := Fin.snoc Ms (fun z z' => if z = z' then 1 else 0)
  have hM'l : M' (Fin.last b) = fun z z' => if z = z' then 1 else 0 := Fin.snoc_last _ _
  have hM'c : ∀ l, M' (Fin.castSucc l) = Ms l := fun l => Fin.snoc_castSucc _ _ _
  have rows : ∀ x : {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀}, P.rowBlock x.1 = some P.l₀ :=
    fun x => (P.blockOf_eq_inl_iff x.1 P.l₀).mp x.2
  have blowUp : ∀ l x y, (supportComponentTables (M1 ∘ σ) P.blockOf (.inl P.l₀) ∘ Fin.castSucc) l x y =
      M' l (κ x) (κ y) := by
    intro l x y
    refine Fin.lastCases ?_ (fun l => ?_) l
    · change M1 (σ (Fin.castSucc (Fin.last b))) x.1 y.1 = M' (Fin.last b) (κ x) (κ y)
      rw [hσt, hM'l]
      refine (Bs.cup_read x.1 y.1 (rows x) (rows y)).trans ?_
      beta_reduce
      congr
    · change M1 (σ (Fin.castSucc (Fin.castSucc l))) x.1 y.1 = M' (Fin.castSucc l) (κ x) (κ y)
      rw [hσl, hN, hM'c, rd l x.1 y.1 (rows x) (rows y)]
  have acc5 := (binaryPaletteAccessU_compress host F _ M' _ κ (P.a * P.w P.tag₀)
    (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero (P.w_ne _)))
    (card_rootBlock P) blowUp acc4 (Fin.last b) (fun x y => by
      rw [blowUp, hM'l]
      beta_reduce
      congr)).1
  have acc6 := binaryPaletteAccessU_sub host F M' _ Fin.castSucc acc5
  have hM : M' ∘ Fin.castSucc = Ms := funext fun l => hM'c l
  have hz : ((ch1 ∘ σ) ∘ Fin.castSucc) ∘ Fin.castSucc = fun _ : Fin b => (0 : ℤ) :=
    funext fun j => hch _
  rw [hM, hz] at acc6
  exact paletteAccess_of_U_zero host F Ms _ (fun _ => rfl) acc6

end SymPlGH.Hardness.Sorted.Pump
