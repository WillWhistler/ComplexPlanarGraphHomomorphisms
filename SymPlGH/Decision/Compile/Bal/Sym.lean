module

public import SymPlGH.Decision.Compile.Bal.Checks
public import SymPlGH.Decision.Compile.Parts

/-!
# Symbolic readings of the structure maps of a shape

Theorem 45.2 (products, isometries and the like are polynomial tests in real coordinates) and
Section 43. From symbolic matrices `Ms` for the matrices of the list, the balancing
projection of a letter list (`Shape.sP`), the actions of the basis of the reference on its first and
last letter (`Shape.sLl`, `Shape.sRl`) and the readings of composites, tensor products, whiskerings,
adjoints, associators and unitors (`Shape.scomp`, `Shape.stens`, ...) are symbolic matrices. In a
model whose flat matrices are the values of `Ms`, each of them evaluates to the reading of the
corresponding map (`Model.eval_sP`, `Model.eval_scomp`, ...).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The size of a code list. -/
def csz (l : List ℕ) : ℕ := szL s.cdim l

/-- The symbolic left action of the basis element `i` on the code `c`. -/
def sL1 (c i : ℕ) : SM := boxS (s.cdim c) (s.cdim c) (Ms (s.actLIdx c i))

/-- The symbolic right action of the basis element `i` on the code `c`. -/
def sR1 (c i : ℕ) : SM := boxS (s.cdim c) (s.cdim c) (Ms (s.actRIdx c i))

/-- The symbolic left action on the first letter of a code list. -/
def sLl : List ℕ → ℕ → SM
  | [], _ => []
  | [c], i => s.sL1 Ms c i
  | c :: d :: l, i => kronS (s.cdim c) (s.cdim c) (s.csz (d :: l)) (s.csz (d :: l)) (s.sL1 Ms c i)
      (idS (s.csz (d :: l)))

/-- The symbolic right action on the last letter of a code list. -/
def sRl : List ℕ → ℕ → SM
  | [], _ => []
  | [c], i => s.sR1 Ms c i
  | c :: d :: l, i => kronS (s.cdim c) (s.cdim c) (s.csz (d :: l)) (s.csz (d :: l))
      (idS (s.cdim c)) (sRl (d :: l) i)

/-- **The symbolic balancing projection** of a code list. -/
def sP : List ℕ → SM
  | [] => idS 1
  | [c] => idS (s.cdim c)
  | c :: d :: l => sumS (s.cdim c * s.csz (d :: l)) (s.cdim c * s.csz (d :: l))
      ((List.range s.kdim).map fun i => kronS (s.cdim c) (s.cdim c) (s.csz (d :: l)) (s.csz (d :: l))
        (mulS (s.cdim c) (s.cdim c) (s.cdim c) (s.sR1 Ms c i) (idS (s.cdim c)))
        (mulS (s.csz (d :: l)) (s.csz (d :: l)) (s.csz (d :: l)) (s.sLl Ms (d :: l) i) (sP (d :: l))))

/-- The symbolic left action map `K l → l`, cut down by the projection. -/
def sAL (l : List ℕ) : SM :=
  tab (s.csz l) (s.kdim * s.csz l) fun m j =>
    getE (mulS (s.csz l) (s.csz l) (s.csz l) (s.sLl Ms l (j / s.csz l)) (s.sP Ms l)) m (j % s.csz l)

/-- The symbolic right action map `l K → l`, cut down by the projection. -/
def sAR (l : List ℕ) : SM :=
  tab (s.csz l) (s.csz l * s.kdim) fun m j =>
    getE (mulS (s.csz l) (s.csz l) (s.csz l) (s.sRl Ms l (j % s.kdim)) (s.sP Ms l)) m (j / s.kdim)

/-- The symbolic composite `g ∘ f` of `F : lX → lY` and `G : lY → lZ`. -/
def scomp (lX lY lZ : List ℕ) (G F : SM) : SM := mulS (s.csz lZ) (s.csz lY) (s.csz lX) G F

/-- The symbolic tensor product of `F : lX → lY` and `G : lX' → lY'`. -/
def stens (lX lY lX' lY' : List ℕ) (F G : SM) : SM :=
  mulS (s.csz (lY ++ lY')) (s.csz (lY ++ lY')) (s.csz (lX ++ lX')) (s.sP Ms (lY ++ lY'))
    (kronS (s.csz lY) (s.csz lX) (s.csz lY') (s.csz lX') F G)

/-- The symbolic whiskering `W ◁ g` of `G : lY → lZ`. -/
def swl (lW lY lZ : List ℕ) (G : SM) : SM := s.stens Ms lW lW lY lZ (s.sP Ms lW) G

/-- The symbolic whiskering `f ▷ W` of `F : lX → lY`. -/
def swr (lX lY lW : List ℕ) (F : SM) : SM := s.stens Ms lX lY lW lW F (s.sP Ms lW)

/-- The symbolic adjoint of `F : lX → lY`. -/
def sadj (lX lY : List ℕ) (F : SM) : SM := adjS (s.csz lY) (s.csz lX) F

/-- The symbolic left unitor of `lX`. -/
def slu (lX : List ℕ) : SM :=
  mulS (s.csz lX) (s.csz (0 :: lX)) (s.csz (0 :: lX)) (s.sAL Ms lX) (s.sP Ms (0 :: lX))

/-- The symbolic right unitor of `lX`. -/
def sru (lX : List ℕ) : SM :=
  mulS (s.csz lX) (s.csz (lX ++ [0])) (s.csz (lX ++ [0])) (s.sAR Ms lX) (s.sP Ms (lX ++ [0]))

end Shape

/-- Proves that a code list is a code list of the shape (`Shape.Inner`): a hypothesis, or a list built from
the code `0` of the reference and letter codes. -/
syntax "inner_codes" : tactic

macro_rules | `(tactic| inner_codes) => `(tactic| assumption)

macro_rules
  | `(tactic| inner_codes) => `(tactic| ((try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil,
      Shape.inner_singleton, Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Nat.zero_le, and_self, and_true,
      true_and] at *) <;> (try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil,
      Shape.inner_singleton, Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Nat.zero_le, and_self, and_true,
      true_and, *]) <;> done))

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- For codes within range, the model letter dimension is the shape letter dimension. -/
theorem dim_le {c : ℕ} (hc : c ≤ s.ncode) : M.r.dim c = s.cdim c := M.dim_eq c hc

/-- For inner code lists, the model size is the shape size. -/
theorem szL_r {l : List ℕ} (hl : s.Inner l) : szL M.r.dim l = s.csz l := M.szL_inner hl

/-- The symbolic left action on an inner letter evaluates to the flat left action. -/
theorem eval_sL1 (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (c : ℕ) {i : ℕ} (hi : i < s.kdim)
    (hc : s.Inner [c] := by inner_codes) :
    SM.eval y (s.sL1 Ms c i) = M.r.lact [c] i := by
  rw [Shape.sL1, eval_boxS, hM, M.lact_one c (Shape.inner_singleton.1 hc) i hi]

/-- The symbolic right action on an inner letter evaluates to the flat right action. -/
theorem eval_sR1 (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (c : ℕ) {i : ℕ} (hi : i < s.kdim)
    (hc : s.Inner [c] := by inner_codes) :
    SM.eval y (s.sR1 Ms c i) = M.r.ract [c] i := by
  rw [Shape.sR1, eval_boxS, hM, M.ract_one c (Shape.inner_singleton.1 hc) i hi]

/-- The symbolic left action on a nonempty inner list evaluates to the flat left action. -/
theorem eval_sLl_aux (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i : ℕ} (hi : i < s.kdim) :
    ∀ l : List ℕ, l ≠ [] → s.Inner l → SM.eval y (s.sLl Ms l i) = M.r.lact l i
  | [], h, _ => absurd rfl h
  | [c], _, hl => M.eval_sL1 hM c hi hl
  | c :: d :: l, _, hl => by
    have hl' := Shape.inner_cons.1 hl
    rw [Shape.sLl, eval_kronS, eval_idS, M.eval_sL1 hM c hi (Shape.inner_singleton.2 hl'.1),
      M.lact_cons c (d :: l) (by simp), M.szL_r hl'.2, M.dim_le hl'.1]

/-- The symbolic left action on a nonempty inner code list evaluates to the left action of the
    model. -/
theorem eval_sLl (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i : ℕ} (hi : i < s.kdim) (l : List ℕ) (hl : l ≠ [])
    (il : s.Inner l := by inner_codes) : SM.eval y (s.sLl Ms l i) = M.r.lact l i :=
  M.eval_sLl_aux hM hi l hl il

/-- The symbolic right action on a nonempty inner list evaluates to the flat right action. -/
theorem eval_sRl_aux (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i : ℕ} (hi : i < s.kdim) :
    ∀ l : List ℕ, l ≠ [] → s.Inner l → SM.eval y (s.sRl Ms l i) = M.r.ract l i
  | [], h, _ => absurd rfl h
  | [c], _, hl => M.eval_sR1 hM c hi hl
  | c :: d :: l, _, hl => by
    have hl' := Shape.inner_cons.1 hl
    rw [Shape.sRl, eval_kronS, eval_idS, eval_sRl_aux hM hi (d :: l) (by simp) hl'.2,
      M.ract_cons c (d :: l) (by simp), M.szL_r hl'.2, M.dim_le hl'.1]

/-- The symbolic right action on a nonempty inner code list evaluates to the right action of the
    model. -/
theorem eval_sRl (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i : ℕ} (hi : i < s.kdim) (l : List ℕ) (hl : l ≠ [])
    (il : s.Inner l := by inner_codes) : SM.eval y (s.sRl Ms l i) = M.r.ract l i :=
  M.eval_sRl_aux hM hi l hl il

/-- The symbolic projection of a nonempty inner list evaluates to the flat projection. -/
theorem eval_sP_aux (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    ∀ l : List ℕ, l ≠ [] → s.Inner l → SM.eval y (s.sP Ms l) = M.r.fP l
  | [], h, _ => absurd rfl h
  | [c], _, hl => by rw [Shape.sP, eval_idS, M.fProgram_single, M.dim_le (Shape.inner_singleton.1 hl)]
  | c :: d :: l, _, hl => by
    have hl' := Shape.inner_cons.1 hl
    rw [Shape.sP, eval_sumS, List.map_map, list_sum_range_map', M.fProgram_cons c (d :: l) (by simp),
      fbox_of_boxed]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [Function.comp_apply, eval_kronS, eval_mulS, eval_idS,
        M.eval_sR1 hM c hi' (Shape.inner_singleton.2 hl'.1), M.eval_sLl_aux hM hi' (d :: l) (by simp) hl'.2,
        eval_sP_aux hM (d :: l) (by simp) hl'.2, M.dim_le hl'.1, M.szL_r hl'.2, Shape.csz]
    · exact Boxed.sum _ fun i _ => by
        simp only [Function.comp_apply, eval_kronS]; exact boxed_fkron _ _ _ _ _ _

/-- The symbolic projection on a nonempty inner code list evaluates to the projection of the model. -/
theorem eval_sP (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (l : List ℕ) (hl : l ≠ [])
    (il : s.Inner l := by inner_codes) : SM.eval y (s.sP Ms l) = M.r.fP l :=
  M.eval_sP_aux hM l hl il

/-- The symbolic left action map evaluates to the flat left action map. -/
theorem eval_sAL (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {l : List ℕ} (hl : l ≠ [])
    (il : s.Inner l := by inner_codes) :
    SM.eval y (s.sAL Ms l) = fActL s.kdim (s.csz l) fun i =>
      fmul (s.csz l) (s.csz l) (s.csz l) (M.r.lact l i) (M.r.fP l) := by
  funext m j
  simp only [Shape.sAL, SM.eval, getE_tab, fActL]
  split_ifs with h
  · have hi : j / s.csz l < s.kdim := div_lt_of_lt_mul' h.2
    have := congrFun (congrFun (show SM.eval y (mulS (s.csz l) (s.csz l) (s.csz l)
        (s.sLl Ms l (j / s.csz l)) (s.sP Ms l)) = _ from by
      rw [eval_mulS, M.eval_sLl hM hi l hl il, M.eval_sP hM l hl il]) m) (j % s.csz l)
    exact this
  · simp

/-- The symbolic right action map evaluates to the flat right action map. -/
theorem eval_sAR (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {l : List ℕ} (hl : l ≠ [])
    (il : s.Inner l := by inner_codes) :
    SM.eval y (s.sAR Ms l) = fActR s.kdim (s.csz l) fun i =>
      fmul (s.csz l) (s.csz l) (s.csz l) (M.r.ract l i) (M.r.fP l) := by
  funext m j
  simp only [Shape.sAR, SM.eval, getE_tab, fActR]
  split_ifs with h
  · have hk : 0 < s.kdim := pos_of_lt_mul_right h.2
    have hi : j % s.kdim < s.kdim := Nat.mod_lt _ hk
    have := congrFun (congrFun (show SM.eval y (mulS (s.csz l) (s.csz l) (s.csz l)
        (s.sRl Ms l (j % s.kdim)) (s.sP Ms l)) = _ from by
      rw [eval_mulS, M.eval_sRl hM hi l hl il, M.eval_sP hM l hl il]) m) (j / s.kdim)
    exact this
  · simp

variable {X Y Z X' Y' : M.C}

/-- The symbolic composite of symbolic readings of two maps evaluates to the reading of their
    composite. -/
theorem eval_scomp {lX lY lZ : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY)
    (hZ : M.r.ol Z = lZ) {f : X ⟶ Y} {g : Y ⟶ Z} {F G : SM} (hF : SM.eval y F = M.r.read f)
    (hG : SM.eval y G = M.r.read g) (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes)
    (iZ : s.Inner lZ := by inner_codes) :
    SM.eval y (s.scomp lX lY lZ G F) = M.r.read (f ≫ g) := by
  subst hX hY hZ
  rw [Shape.scomp, eval_mulS, hF, hG, M.r.read_comp, mL, M.szL_r iX, M.szL_r iY, M.szL_r iZ]

/-- The symbolic tensor of symbolic readings of two maps evaluates to the reading of their tensor. -/
theorem eval_stens (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX lY lX' lY' : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hX' : M.r.ol X' = lX') (hY' : M.r.ol Y' = lY')
    (hne : lY ≠ []) {f : X ⟶ Y} {g : X' ⟶ Y'} {F G : SM} (hF : SM.eval y F = M.r.read f)
    (hG : SM.eval y G = M.r.read g) (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes)
    (iX' : s.Inner lX' := by inner_codes) (iY' : s.Inner lY' := by inner_codes) :
    SM.eval y (s.stens Ms lX lY lX' lY' F G) = M.r.read (f ⊗ₘ g) := by
  subst hX hY hX' hY'
  have iXX := Shape.inner_append.2 ⟨iX, iX'⟩
  have iYY := Shape.inner_append.2 ⟨iY, iY'⟩
  rw [Shape.stens, eval_mulS, eval_kronS, hF, hG, M.eval_sP hM _ (by simp [hne]) iYY, M.r.read_tensor, mL, kL]
  simp only [M.szL_r iX, M.szL_r iY, M.szL_r iX', M.szL_r iY', M.szL_r iXX, M.szL_r iYY, Shape.csz]

/-- The symbolic adjoint of a symbolic reading evaluates to the reading of the adjoint. -/
theorem eval_sadj {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) {f : X ⟶ Y} {F : SM}
    (hF : SM.eval y F = M.r.read f) (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    SM.eval y (s.sadj lX lY F) = M.r.read (M.d.adjoint f) := by
  subst hX hY
  rw [Shape.sadj, eval_adjS, hF, M.r.read_adjoint, aL, M.szL_r iX, M.szL_r iY]

/-- The symbolic projection of an object evaluates to the reading of its identity. -/
theorem eval_sP_id (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX := by inner_codes) : SM.eval y (s.sP Ms lX) = M.r.read (𝟙 X) := by
  subst hX; rw [M.eval_sP hM _ hne iX, M.r.read_id]

/-- The symbolic left whiskering evaluates to the reading of the left whiskering. -/
theorem eval_swl (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lW lY lZ : List ℕ} {W : M.C}
    (hW : M.r.ol W = lW) (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hne : lW ≠ []) {g : Y ⟶ Z}
    {G : SM} (hG : SM.eval y G = M.r.read g) (iW : s.Inner lW := by inner_codes)
    (iY : s.Inner lY := by inner_codes) (iZ : s.Inner lZ := by inner_codes) :
    SM.eval y (s.swl Ms lW lY lZ G) = M.r.read (W ◁ g) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact M.eval_stens hM hW hW hY hZ hne (M.eval_sP_id hM hW hne iW) hG iW iW iY iZ

/-- The symbolic right whiskering evaluates to the reading of the right whiskering. -/
theorem eval_swr (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX lY lW : List ℕ} {W : M.C}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hW : M.r.ol W = lW) (hne : lY ≠ []) (hneW : lW ≠ [])
    {f : X ⟶ Y} {F : SM} (hF : SM.eval y F = M.r.read f) (iX : s.Inner lX := by inner_codes)
    (iY : s.Inner lY := by inner_codes) (iW : s.Inner lW := by inner_codes) :
    SM.eval y (s.swr Ms lX lY lW F) = M.r.read (f ▷ W) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact M.eval_stens hM hX hY hW hW hne hF (M.eval_sP_id hM hW hneW iW) iX iY iW iW

/-- The symbolic projection on the list `lX ++ (lY ++ lZ)` evaluates to the reading of the
    associator of `X`, `Y`, `Z`. -/
theorem eval_sassoc (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX lY lZ : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hne : lX ≠ [])
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) (iZ : s.Inner lZ := by inner_codes) :
    SM.eval y (s.sP Ms (lX ++ (lY ++ lZ))) = M.r.read (α_ X Y Z).hom := by
  subst hX hY hZ
  rw [M.eval_sP hM _ (by simp [hne]) (Shape.inner_append.2 ⟨iX, Shape.inner_append.2 ⟨iY, iZ⟩⟩),
    M.r.read_assoc]

/-- The symbolic left unitor evaluates to the reading of the left unitor. -/
theorem eval_slu (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX := by inner_codes) : SM.eval y (s.slu Ms lX) = M.r.read (λ_ X).hom := by
  subst hX
  have i0 : s.Inner (0 :: M.r.ol X) := Shape.inner_cons.2 ⟨Nat.zero_le _, iX⟩
  rw [Shape.slu, eval_mulS, M.eval_sAL hM hne iX, M.eval_sP hM _ (by simp) i0, M.r.read_leftUnitor, mL,
    M.u_eq, M.szL_r iX, M.szL_r i0, M.dim_zero]
  simp only [mL, M.szL_r iX]

/-- The symbolic right unitor evaluates to the reading of the right unitor. -/
theorem eval_sru (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX := by inner_codes) : SM.eval y (s.sru Ms lX) = M.r.read (ρ_ X).hom := by
  subst hX
  have i0 : s.Inner (M.r.ol X ++ [0]) := Shape.inner_append.2 ⟨iX, Shape.inner_zero⟩
  rw [Shape.sru, eval_mulS, M.eval_sAR hM hne iX, M.eval_sP hM _ (by simp) i0, M.r.read_rightUnitor, mL,
    M.u_eq, M.szL_r iX, M.szL_r i0, M.dim_zero]
  simp only [mL, M.szL_r iX]

end Model

end SymPlGH.Decision.Compile.Bal
