module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutDims
public import SymPlGH.Decision.Compile.Bal.OddCol.OddBridges
public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Paper.Section44PrintedRows

/-!
# The connecting wires of Theorem 44.4 (Table 45.bounds, row 18)

Theorem 44.4, Step 2 of the proof: for a component `c` the connecting wire `J_c` is a nonzero path from `c` to the
chosen component of its class, a shortest chain of parts through different components, hence of length at most
`ν_num − 1`; a path of `k ≥ 1` parts has dimension at most `n_P^k` and an empty path at most `ν_num ≤ n_P`. So each
connecting wire has dimension at most `n_P^{ν_num − 1}` (row 18).

In the library the connecting wires are the bridges `D_i`, `D'_i` of all simple units (`allBridges`): the empty
bridge (the range of the simple unit) at a chosen unit, and otherwise the cut path `bpath` of fewer than `m` tokens
and its dual.

* `card_ranges_tensor_unit`: the right unitor keeps the realized size;
* `card_path_le_of_ne_nil`: a nonempty cut path of `n` tokens realized with at most `p` coordinates each is realized
  with at most `p^n` coordinates;
* `length_bpath_le`, `allBridges_Db_cases`: a bridge is the unit range or a path of between one and `m − 1` tokens;
* `card_allBridges_le_pow`: **the bridges are realized within `p^(n − 1)`** when the simple units and the reference
  are at most `n ≤ p`;
* `length_connWire_printed`, `card_connWire_printed`: **row 18 at the bridges of the odd column**: length at most
  `ν_num − 1` and dimension at most `n_P^{ν_num − 1}`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Tensor.Symmetry SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Nonempty paths -/

section Paths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The right unitor keeps the realized size of a range.** -/
theorem card_ranges_tensor_unit (A : TargetRanges d) :
    Fintype.card (G.ranges.obj (A ⊗ 𝟙_ (TargetRanges d))).bim.ι = Fintype.card (G.ranges.obj A).bim.ι :=
  card_eq_of_iso
    { hom := G.ranges.map (ρ_ A).hom
      inv := G.ranges.map (ρ_ A).inv
      hom_inv_id := by rw [← G.ranges.map_comp, Iso.hom_inv_id, G.ranges.map_id]
      inv_hom_id := by rw [← G.ranges.map_comp, Iso.inv_hom_id, G.ranges.map_id] }

/-- **A nonempty cut path of `n` tokens is realized with at most `p^n` coordinates** when every token is realized
with at most `p` (Theorem 44.4, Step 2: a path of `k ≥ 1` parts has dimension at most `n_P^k`). -/
theorem card_path_le_of_ne_nil {g : LoopGraph} (S : CutSetting g d) {p : ℕ}
    (hp : ∀ t, Fintype.card (G.obj (S.tobj t)).bim.ι ≤ p) :
    ∀ X : List (Tok S.m S.Γ), X ≠ [] → Fintype.card (G.ranges.obj (S.path X)).bim.ι ≤ p ^ X.length
  | [], h => absurd rfl h
  | [t], _ => by
    show Fintype.card (G.ranges.obj (S.obj t ⊗ 𝟙_ (TargetRanges d))).bim.ι ≤ p ^ 1
    rw [card_ranges_tensor_unit, pow_one]
    exact (card_ranges_le G _).trans (hp t)
  | t :: t' :: X, _ => by
    show Fintype.card (G.ranges.obj (S.obj t ⊗ S.path (t' :: X))).bim.ι ≤ _
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    have h1 : Fintype.card (G.ranges.obj (S.obj t)).bim.ι ≤ p := (card_ranges_le G _).trans (hp t)
    have h2 := card_path_le_of_ne_nil S hp (t' :: X) (List.cons_ne_nil _ _)
    calc _ ≤ p * p ^ (t' :: X).length := Nat.mul_le_mul h1 h2
      _ = p ^ (t :: t' :: X).length := by simp only [List.length_cons]; ring

end Paths

/-! ### The bridges of all simple units -/

section Bridges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  (Od : OddDetectorData d)
  {hL hR : ℕ} (L : LetterData (naturalDagger Od.Xs) hL hR) (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- **A bridge path has between one and `m − 1` tokens** (Theorem 44.4, Step 2: a connecting wire has length at most
`ν_num − 1`). -/
theorem length_bpath_le {a₀ : Fin Us.m} (b : Others L Us a₀) :
    1 ≤ (bpath L Us a₀ b).length ∧ (bpath L Us a₀ b).length ≤ Us.m - 1 := by
  have h := bpath_spec L Us a₀ b
  refine ⟨List.length_pos_iff.2 h.2.2.2, ?_⟩
  have := h.2.2.1
  omega

/-- **A bridge is the range of its simple unit or a cut path of between one and `m − 1` tokens**, with its dual
bridge the dual path. -/
theorem allBridges_Db_cases (i : Fin Us.m) :
    ((allBridges L Us τ org horg hfix).Db i = unitObj ((L.joinSetting Us).o_proj (org i)) ∧
        (allBridges L Us τ org horg hfix).Db' i = unitObj ((L.joinSetting Us).o_proj (org i))) ∨
      ∃ X : List (Tok Us.m L.Γ), 1 ≤ X.length ∧ X.length ≤ Us.m - 1 ∧
        (allBridges L Us τ org horg hfix).Db i = (L.joinSetting Us).path X ∧
        (allBridges L Us τ org horg hfix).Db' i = (L.joinSetting Us).path (dualW Tok.dual X) := by
  change (bDb L Us (org i) (relIdx L Us org horg i) = _ ∧ bDb' L Us (org i) (relIdx L Us org horg i) = _) ∨
    ∃ X : List (Tok Us.m L.Γ), 1 ≤ X.length ∧ X.length ≤ Us.m - 1 ∧
      bDb L Us (org i) (relIdx L Us org horg i) = _ ∧ bDb' L Us (org i) (relIdx L Us org horg i) = _
  rcases relIdx L Us org horg i with _ | b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨bpath L Us (org i) b, (length_bpath_le Od L Us b).1, (length_bpath_le Od L Us b).2, rfl, rfl⟩

/-- **The bridges of all simple units are realized within `p^(n − 1)`** (Theorem 44.4, Step 2, Table 45.bounds,
row 18) when the tokens are realized within `p`, the reference and the number of simple units are at most `n`, and
`n ≤ p`: an empty bridge is a range of the unit, of size at most `n ≤ p^(n − 1)`, and the other bridges are paths of
between one and `n − 1` tokens. -/
theorem card_allBridges_le_pow {p n : ℕ}
    (hp : ∀ t, Fintype.card ((G.toNatural Od.Xs).obj ((L.joinSetting Us).tobj t)).bim.ι ≤ p) (hkn : F.k ≤ n)
    (hmn : Us.m ≤ n) (hnp : n ≤ p) (i : Fin Us.m) :
    Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges L Us τ org horg hfix).Db i))).bim.ι ≤ p ^ (n - 1) ∧
      Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges L Us τ org horg hfix).Db' i))).bim.ι ≤
        p ^ (n - 1) := by
  have hunit : ∀ a₀, Fintype.card ((G.toNatural Od.Xs).ranges.obj
      (unitObj ((L.joinSetting Us).o_proj a₀))).bim.ι ≤ p ^ (n - 1) := fun a₀ => by
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card ((G.toNatural Od.Xs).obj (𝟙_ (NaturalCat Od.Xs))).bim.ι ≤ _
    rw [card_unit_obj_eq]
    refine hkn.trans ?_
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · exact hnp.trans (Nat.le_self_pow (by omega) _)
  have hpath : ∀ X : List (Tok Us.m L.Γ), 1 ≤ X.length → X.length ≤ Us.m - 1 →
      Fintype.card ((G.toNatural Od.Xs).ranges.obj ((L.joinSetting Us).path X)).bim.ι ≤ p ^ (n - 1) := by
    intro X h1 h2
    refine (card_path_le_of_ne_nil (G.toNatural Od.Xs) (L.joinSetting Us) hp X
      (List.length_pos_iff.1 h1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rcases allBridges_Db_cases Od L Us τ org horg hfix i with ⟨h1, h2⟩ | ⟨X, hX1, hX2, h1, h2⟩
  · rw [h1, h2]
    exact ⟨(card_natUnit_le G Od _).trans (hunit _), (card_natUnit_le G Od _).trans (hunit _)⟩
  · rw [h1, h2]
    refine ⟨(card_natUnit_le G Od _).trans (hpath X hX1 hX2), (card_natUnit_le G Od _).trans ?_⟩
    exact hpath _ ((length_dualW _ _).symm ▸ hX1) ((length_dualW _ _).symm ▸ hX2)

end Bridges

/-! ### The corner objects of token words -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The corner object of a token word of at most `e` tokens is realized within `p^e`** when the tokens are
realized within `p ≥ 1` and the reference within `p^e` (Theorem 44.4, Step 2: a path of `k ≥ 1` parts has dimension
at most `n_P^k`, an empty path at most `ν_num`). -/
theorem card_inCorner_le_pow {g : LoopGraph} (S : CutSetting g d) (a : Fin S.m) [Fact (UnitProj d (S.o a))]
    {p e : ℕ} (hp : ∀ t, Fintype.card (G.obj (S.tobj t)).bim.ι ≤ p) (hp1 : 1 ≤ p) (hk : F.k ≤ p ^ e)
    (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X) (hXe : X.length ≤ e) :
    Fintype.card (G.ranges.obj (S.inCorner a X hX).obj).bim.ι ≤ p ^ e := by
  obtain ⟨e', he'⟩ := S.exists_iso_inCorner a X hX
  refine (card_le_of_isometry G.ranges e' he').trans ?_
  rcases X with _ | ⟨t, X⟩
  · exact (card_path_le G S hp le_rfl []).trans (by simpa using hk)
  · exact (card_path_le_of_ne_nil G S hp _ (List.cons_ne_nil _ _)).trans (Nat.pow_le_pow_right hp1 hXe)

end Corner

/-! ### Row 18 at the bridges of the odd column -/

section Printed

open SymPlGH.Paper.PrintedRows SymPlGH.Decision.Branch SymPlGH.Decision.Run

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Od : OddDetectorData d) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor d F) {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G)
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))

/-- The chain dimension bound of the code is `n_P` at a positive number of labels, and its power at the exponent
`ν_num − 1` is `n_P^{ν_num − 1}` at every number of labels. -/
theorem oddDimP_pow_eq (x : OddInts) :
    oddDimP (oddTableQ x.1 x.2.1) ^ (nuNum x.1 - 1) = nP x.1 ^ (nuNum x.1 - 1) := by
  rcases Nat.eq_zero_or_pos x.1 with h | h
  · have : nuNum x.1 = 1 := by simp [nuNum, nPrime, h]
    rw [this]
    simp
  · congr 1
    have hK1 : 1 ≤ oddTableK (oddTableQ x.1 x.2.1) :=
      Nat.one_le_pow _ _ (Nat.pow_pos h)
    refine max_eq_right ?_
    show oddTableK (oddTableQ x.1 x.2.1) ≤ (oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) ^ 3
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos h)).trans (Nat.le_self_pow (by norm_num) _)

/-- **Row 18, first quantity, at the bridges of the odd column** (Theorem 44.4, Step 2): every bridge that is not
the range of its simple unit is a cut path of between one and `ν_num − 1` tokens. -/
theorem length_connWire_printed (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) {a₀ : Fin (oddUs (Od := Od) rows fin).m}
    (b : Others I.W.toLetterData (oddUs rows fin) a₀) :
    1 ≤ (bpath I.W.toLetterData (oddUs rows fin) a₀ b).length ∧
      (bpath I.W.toLetterData (oddUs rows fin) a₀ b).length ≤ nuNum x.1 - 1 := by
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  have h := length_bpath_le Od I.W.toLetterData (oddUs rows fin) b
  have hk' : F.k ≤ nuNum x.1 := hk
  exact ⟨h.1, h.2.trans (by omega)⟩

/-- **Row 18, second quantity, at the bridges of the odd column** (Theorem 44.4, Step 2): the connecting wires
`D_i` and `D'_i` are realized with at most `n_P^{ν_num − 1}` coordinates. -/
theorem card_connWire_printed (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (i : Fin (oddUs (Od := Od) rows fin).m) :
    Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges I.W.toLetterData (oddUs rows fin) τ
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)).Db i))).bim.ι ≤
        nP x.1 ^ (nuNum x.1 - 1) ∧
      Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges I.W.toLetterData (oddUs rows fin) τ
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)).Db' i))).bim.ι ≤
        nP x.1 ^ (nuNum x.1 - 1) := by
  have : ∀ j, Fact (UnitProj (naturalDagger Od.Xs) ((oddUs (Od := Od) rows fin).o j)) :=
    fun j => ⟨((oddUs (Od := Od) rows fin).simple j).proj⟩
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  have hpt : ∀ u, Fintype.card ((G.toNatural Od.Xs).obj (I.W.U u)).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1) :=
    fun u => by
      change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
      rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
      exact I.card_letter (!u)
  rw [← oddDimP_pow_eq x]
  exact card_allBridges_le_pow G Od I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W)
    (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (fun t => by
      rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
      exacts [hpt u, I.card_chain s]) hk (hmF.trans hk) (le_max_left _ _) i

/-- **The carried objects of the odd column are realized within `n_P^{2ν_num − 1}`** (Theorem 44.4, Step 2:
`car(X) = J_c^∨ X J_{c'}` of a part `X` is a path of at most `2ν_num − 1` parts, one part between two connecting wires
of at most `ν_num − 1` parts each): the corner object of the token word of a cut letter. -/
theorem card_carriedObj_printed (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hwn : w.n ≤ x.1) (a : Fin (oddUs (Od := Od) rows fin).m)
    [Fact (UnitProj (naturalDagger Od.Xs) ((I.W.toLetterData.joinSetting (oddUs rows fin)).o a))]
    (t : Cut.CL (cutBr I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
      (oddOrg_fix rows fin I.W)))
    (hX : (I.W.toLetterData.joinSetting (oddUs rows fin)).FitsFrom a a (toksOf I.W.toLetterData (oddUs rows fin) τ
      (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t)) :
    Fintype.card ((G.toNatural Od.Xs).ranges.obj ((I.W.toLetterData.joinSetting (oddUs rows fin)).inCorner a
      (toksOf I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
        (oddOrg_fix rows fin I.W) t) hX).obj).bim.ι ≤ nP x.1 ^ (2 * nuNum x.1 - 1) := by
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  have hpt : ∀ u, Fintype.card ((G.toNatural Od.Xs).obj (I.W.U u)).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1) :=
    fun u => by
      change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
      rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
      exact I.card_letter (!u)
  have hK : oddTableK (oddTableQ x.1 x.2.1) = nuNum x.1 := rfl
  have hKP : oddTableK (oddTableQ x.1 x.2.1) ≤ oddDimP (oddTableQ x.1 x.2.1) := le_max_left _ _
  have hK1 : 1 ≤ oddTableK (oddTableQ x.1 x.2.1) := oddTableK_pos _
  have hx1 : 0 < x.1 := by
    have h0 : I.cc.2.2.1 ≠ 0 := I.nz.out
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    have h1 : I.cc.2.2.1 ≤ x.1 := by
      rw [Nat.pow_left_injective (by norm_num) h4]
      exact hwn
    omega
  have hpow : oddDimP (oddTableQ x.1 x.2.1) ^ (2 * nuNum x.1 - 1) = nP x.1 ^ (2 * nuNum x.1 - 1) := by
    congr 1
    refine max_eq_right ?_
    show oddTableK (oddTableQ x.1 x.2.1) ≤ (oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) ^ 3
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx1)).trans (Nat.le_self_pow (by norm_num) _)
  have hl := toksOf_length I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
    (oddOrg_fix rows fin I.W) t
  have hKn : oddTableK (oddTableQ x.1 x.2.1) ≤ nuNum x.1 := le_of_eq hK
  have hXe : (toksOf I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
      (oddOrg_fix rows fin I.W) t).length ≤ 2 * nuNum x.1 - 1 := by
    have := hmF.trans hk
    omega
  have hkP : F.k ≤ oddDimP (oddTableQ x.1 x.2.1) ^ (2 * nuNum x.1 - 1) :=
    hk.trans (hKP.trans (Nat.le_self_pow (by omega) _))
  have hT : ∀ t, Fintype.card ((G.toNatural Od.Xs).obj ((I.W.toLetterData.joinSetting (oddUs rows fin)).tobj t)).bim.ι
      ≤ oddDimP (oddTableQ x.1 x.2.1) := fun t => by
    rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
    exacts [hpt u, I.card_chain s]
  have := card_inCorner_le_pow (G.toNatural Od.Xs) _ a hT (hK1.trans hKP) hkP _ hX hXe
  exact this.trans_eq hpow

include I in
/-- The number of labels is positive at column inputs with at most `x.1` labels of the certificate. -/
theorem pos_of_columnInputs (hwn : w.n ≤ x.1) : 0 < x.1 := by
  have h0 : I.cc.2.2.1 ≠ 0 := I.nz.out
  have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
    rw [← I.q₀_eq]
    exact I.hq.symm
  have h1 : I.cc.2.2.1 ≤ x.1 := by
    rw [Nat.pow_left_injective (by norm_num) h4]
    exact hwn
  omega

/-- At a positive number of labels the chain dimension bound of the code is `n_P`. -/
theorem oddDimP_eq_nP {x : OddInts} (hx1 : 0 < x.1) : oddDimP (oddTableQ x.1 x.2.1) = nP x.1 := by
  refine max_eq_right ?_
  show oddTableK (oddTableQ x.1 x.2.1) ≤ (oddTableK (oddTableQ x.1 x.2.1) * oddTableQ x.1 x.2.1) ^ 3
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx1)).trans (Nat.le_self_pow (by norm_num) _)

/-- **The token word of a cut letter of the odd column has at most `2ν_num − 1` tokens** (Theorem 44.4, Step 2: a
part between two connecting wires of at most `ν_num − 1` parts each). -/
theorem length_toksOf_printed (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1))
    (t : Cut.CL (cutBr I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
      (oddOrg_fix rows fin I.W))) :
    (toksOf I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
      (oddOrg_fix rows fin I.W) t).length ≤ 2 * nuNum x.1 - 1 := by
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  have hl := toksOf_length I.W.toLetterData (oddUs rows fin) τ (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
    (oddOrg_fix rows fin I.W) t
  have hKn : oddTableK (oddTableQ x.1 x.2.1) = nuNum x.1 := rfl
  have := hmF.trans hk
  omega

omit I in
/-- **A corner object of a token word of at most `2ν_num − 1` tokens is realized within `n_P^{2ν_num − 1}`**, at
any cut setting whose tokens are realized within the chain dimension bound of the code (Theorem 44.4, Step 2; the
objects `car(X)` of the carried wires). -/
theorem card_inCorner_printed {g : LoopGraph} (S : CutSetting g (naturalDagger Od.Xs)) (a : Fin S.m)
    [Fact (UnitProj (naturalDagger Od.Xs) (S.o a))]
    (hp : ∀ t, Fintype.card ((G.toNatural Od.Xs).obj (S.tobj t)).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1))
    (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hx1 : 0 < x.1) (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X)
    (hXl : X.length ≤ 2 * nuNum x.1 - 1) :
    Fintype.card ((G.toNatural Od.Xs).ranges.obj (S.inCorner a X hX).obj).bim.ι ≤ nP x.1 ^ (2 * nuNum x.1 - 1) := by
  have hK : oddTableK (oddTableQ x.1 x.2.1) = nuNum x.1 := rfl
  have hKP : oddTableK (oddTableQ x.1 x.2.1) ≤ oddDimP (oddTableQ x.1 x.2.1) := le_max_left _ _
  have hK1 : 1 ≤ oddTableK (oddTableQ x.1 x.2.1) := oddTableK_pos _
  have hkP : F.k ≤ oddDimP (oddTableQ x.1 x.2.1) ^ (2 * nuNum x.1 - 1) :=
    hk.trans (hKP.trans (Nat.le_self_pow (by omega) _))
  rw [← oddDimP_eq_nP hx1]
  exact card_inCorner_le_pow (G.toNatural Od.Xs) S a hp (hK1.trans hKP) hkP X hX hXl

omit I in
/-- **The realized widened carried objects are within `n_P^{2ν_num − 1}`**: `card_inCorner_printed` through the
flattening of a range of a corner (`card_natReal_flat_le`), the form in which the objects `Z` of the carried wires of
the graded realization are written. -/
theorem card_carriedFlat_printed {ι : Type} {o : ι → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
    [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (o c))] (e : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
    [Fact (UnitProj (naturalDagger Od.Xs) e)]
    (h : ∀ c (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (o c) X →
      SymRange (naturalDagger Od.Xs) e X) (c : ι)
    (Y : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := o c)))
    (hY : Fintype.card ((G.toNatural Od.Xs).ranges.obj Y.obj.X.obj).bim.ι ≤ nP x.1 ^ (2 * nuNum x.1 - 1)) :
    Fintype.card ((natReal Od G).obj (widen (flatSAt e h c Y))).bim.ι ≤ nP x.1 ^ (2 * nuNum x.1 - 1) :=
  (card_natReal_flat_le G Od e h c Y).trans hY

end Printed

end SymPlGH.Decision.Compile.Bal.OddCol
