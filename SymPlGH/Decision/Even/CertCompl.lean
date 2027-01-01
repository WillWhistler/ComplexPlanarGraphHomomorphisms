module

public import SymPlGH.Decision.Even.CertOldGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The completions on a finite generating family

Section 42 (for each name one old word `Z_i` and one of its decomposition columns `v_i : H_i → Z_i`;
completions are checked only for a finite list: each map is bent to a state on an old word `Y`, an expansion
of that state as a finite sum `Σ_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})` is supplied, and equality, both naturality
equations and allowedness of each `J_ν` are checked), in the form in which the slot model decomposes words,
left to right, one letter at a time.

The ninth further identity of a shape carries the **name roles** (`NRoles`):

* for every name code `n ≤ nN` (`0` the unit name `H₀`) a path: a word `Z_n` of oriented table letters with, at
  each letter `y`, an entry of the decomposition `e_{c, ℓ(y)}` of the current name `c`; the path starts at `H₀`
  and ends at `n` (`pathOK`, `vState`). Its column `v_n : H_n → Z_n` is `v_{n'} ⊗ 1_y` composed with the adjoint of
  the entry (`vMat`); the certificate checks `v_n† v_n = 1`;
* for every name `n`, oriented table letter `y` and entry `e ∈ e_{n, ℓ(y)}` with target `k`, the generator
  `Γ_e = (v_n ⊗ 1_y) e† v_k† : Z_k → Z_n y`, bent to the state on `Z_n ++ [y] ++ bentW Z_k` with value
  `Γ_e(b, a)` at `b ++ a.reverse`, given as a coupon in normal form: the column is the reading of `Γ_e`
  (`gammaIds`), the normal form passes the checks of the coupons (`nfIds`), its vacua are vacua of currents of the
  right banks and its maps `J_ν` are listed generators.

A name-0 column of any old word `y₁ … y_r` is `(Γ_{e₁} ⊗ 1) ∘ ⋯ ∘ Γ_{e_r}`, since the intermediate `v† v` cancel;
so every retired state is a sum of plane composites of the maps `J_ν` and vacua. These are the further identities
`complOf`, with laws `ComplLaws`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Finset

/-- **The name roles**: the path of every name code (`(oriented letter, entry index)` per step), and the
generators `((name code, oriented letter, entry index), coupon in normal form)`. -/
abbrev NRoles := List (List (Letter × ℕ)) × List ((ℕ × Letter × ℕ) × NFCoupon)

/-- `NRoles` has a primitive-recursive encoding. -/
instance primcodableNRoles : Primcodable NRoles :=
  Primcodable.prod (α := List (List (Letter × ℕ))) (β := List ((ℕ × Letter × ℕ) × NFCoupon))

/-- The number carried by the ninth further identity of a shape. -/
def header9 (s : Shape) : ℕ :=
  match s.extra.getD 8 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The name roles read from a shape.** -/
def nRolesOf (s : Shape) : NRoles := (Encodable.decode (α := NRoles) (header9 s)).getD default

/-- The path of a name code. -/
def NRoles.path (Nr : NRoles) (n : ℕ) : List (Letter × ℕ) := Nr.1.getD n []

/-- The word `Z_n` of a path. -/
def pathWord (path : List (Letter × ℕ)) : Word := path.map Prod.fst

variable (s : Shape) (R : EvenRoles) (Q : PRoles)

/-- The entry of a step from the name code `c`. -/
def stepEntry (c : ℕ) (p : Letter × ℕ) : ℕ × List ℕ × ℕ := (s.eblk c (Q.rem p.1)).getD p.2 (0, [], 0)

/-- One step of the column tokens: `(name code, dimension of the word, tokens)`. -/
def vStep (st : ℕ × ℕ × List MTok) (p : Letter × ℕ) : ℕ × ℕ × List MTok :=
  ((stepEntry s Q st.1 p).1, st.2.1 * R.dim p.1.1,
    bin (bin st.2.2 [(1, R.dim p.1.1, 0)] 3) (slotTok (stepEntry s Q st.1 p).2.2 ++ [(4, 0, 0)]) 2)

/-- **The tokens of the column `v_n`** of a path, with its end name and the dimension of its word. -/
def vState (path : List (Letter × ℕ)) : ℕ × ℕ × List MTok := path.foldl (vStep s R Q) (0, 1, [(1, 1, 0)])

/-- One step of the check of a path: `(name code, well formed so far)`. -/
def pathStepB (st : ℕ × Bool) (p : Letter × ℕ) : ℕ × Bool :=
  ((stepEntry s Q st.1 p).1, st.2 && decide (p.1.1 < R.letters.length) &&
    decide (p.2 < (s.eblk st.1 (Q.rem p.1)).length) &&
    slotSizeB s (stepEntry s Q st.1 p).2.2 (dimC s (stepEntry s Q st.1 p).1) (dimC s st.1 * R.dim p.1.1))

/-- **A path is well formed**: table letters, listed entries, entry slots of their sizes. -/
def pathOK (path : List (Letter × ℕ)) : Bool := (path.foldl (pathStepB s R Q) (0, true)).2

variable (mat : ℕ → FM)

/-- One step of the column matrix. -/
def vMStep (st : ℕ × ℕ × FM) (p : Letter × ℕ) : ℕ × ℕ × FM :=
  ((stepEntry s Q st.1 p).1, st.2.1 * R.dim p.1.1,
    fmul (st.2.1 * R.dim p.1.1) (dimC s st.1 * R.dim p.1.1) (dimC s (stepEntry s Q st.1 p).1)
      (fkron st.2.1 (dimC s st.1) (R.dim p.1.1) (R.dim p.1.1) st.2.2 (fid (R.dim p.1.1)))
      (fadj (dimC s (stepEntry s Q st.1 p).1) (dimC s st.1 * R.dim p.1.1) (mat (stepEntry s Q st.1 p).2.2)))

/-- **The column `v_n : H_n → Z_n`** of a path, with its end name and the dimension of its word. -/
def vMat (path : List (Letter × ℕ)) : ℕ × ℕ × FM := path.foldl (vMStep s R Q mat) (0, 1, fid 1)

variable {s R Q mat} {lay : EvenLayout} {A : ℕ → FM}

/-- The first component of the vector state along a path agrees with that of the Boolean path step. -/
theorem foldl_vState_fst :
    ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × List MTok) (st' : ℕ × Bool), st.1 = st'.1 →
      (path.foldl (vStep s R Q) st).1 = (path.foldl (pathStepB s R Q) st').1
  | [], _, _, h => h
  | p :: ps, st, st', h => by
    simp only [List.foldl_cons]
    exact foldl_vState_fst ps _ _ (by simp only [vStep, pathStepB, h])

/-- The matrix walk along a path and the token walk keep the same first two components. -/
theorem foldl_vMat_fst :
    ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × FM) (st' : ℕ × ℕ × List MTok), st.1 = st'.1 → st.2.1 = st'.2.1 →
      (path.foldl (vMStep s R Q mat) st).1 = (path.foldl (vStep s R Q) st').1 ∧
      (path.foldl (vMStep s R Q mat) st).2.1 = (path.foldl (vStep s R Q) st').2.1
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | p :: ps, st, st', h1, h2 => by
    simp only [List.foldl_cons]
    exact foldl_vMat_fst ps _ _ (by simp only [vMStep, vStep, h1]) (by simp only [vMStep, vStep, h2])

/-- If the Boolean path check along a path ends with success, the state it started from was
    successful. -/
theorem foldl_pathStepB_ok : ∀ (path : List (Letter × ℕ)) (st : ℕ × Bool),
    (path.foldl (pathStepB s R Q) st).2 = true → st.2 = true
  | [], _, h => h
  | p :: ps, st, h => by
    have := foldl_pathStepB_ok ps _ h
    simp only [pathStepB, Bool.and_eq_true] at this
    exact this.1.1.1

/-- **The column tokens evaluate to the column matrix** along a well-formed path. -/
theorem ev_vState : ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × List MTok) (F : FM) (b : Bool),
    (path.foldl (pathStepB s R Q) (st.1, b)).2 = true →
    Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols st.2.2 (st.2.1, dimC s st.1, F) →
    Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (path.foldl (vStep s R Q) st).2.2
      ((path.foldl (vStep s R Q) st).2.1, dimC s (path.foldl (vStep s R Q) st).1,
        (path.foldl (vMStep s R Q ((evenAug s lay).mat A)) (st.1, st.2.1, F)).2.2)
  | [], st, F, b, _, hE => hE
  | p :: ps, st, F, b, hok, hE => by
    simp only [List.foldl_cons] at hok ⊢
    have h1 := foldl_pathStepB_ok ps _ hok
    simp only [pathStepB, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨-, -⟩, -⟩, hsz⟩ := h1
    have eE := ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols)
      (slotSize_aug (lay := lay) hsz)
    have e1 := Ev.mul (Ev.kron hE (ev_id (R.dim p.1.1))) (Ev.adj eE) rfl
    have := ev_vState ps (vStep s R Q st p) _ _ (by
      show (ps.foldl (pathStepB s R Q) ((stepEntry s Q st.1 p).1, _)).2 = true
      exact hok) e1
    exact this

/-- The token walk along a path multiplies the size by the dimensions of the letters of the path. -/
theorem vState_dim : ∀ (path : List (Letter × ℕ)) (st : ℕ × ℕ × List MTok),
    (path.foldl (vStep s R Q) st).2.1 = st.2.1 * (dimsOf R.dim (pathWord path)).prod
  | [], st => by simp [pathWord, dimsOf]
  | p :: ps, st => by
    simp only [List.foldl_cons]
    rw [vState_dim ps]
    simp only [vStep, pathWord, dimsOf, List.map_cons, List.prod_cons]
    ring

/-! ### The generators -/

variable (s R Q)
variable (lay : EvenLayout) (B : BankRoles) (Nr : NRoles)

/-- The entry of a generator. -/
def genEntry (g : (ℕ × Letter × ℕ) × NFCoupon) : ℕ × List ℕ × ℕ := (s.eblk g.1.1 (Q.rem g.1.2.1)).getD g.1.2.2 (0, [], 0)

/-- The word `Z_n y` of the output of a generator. -/
def genOut (g : (ℕ × Letter × ℕ) × NFCoupon) : Word := pathWord (Nr.path g.1.1) ++ [g.1.2.1]

/-- The word `Z_k` of the input of a generator. -/
def genIn (g : (ℕ × Letter × ℕ) × NFCoupon) : Word := pathWord (Nr.path (genEntry s Q g).1)

/-- **The tokens of `Γ_e = (v_n ⊗ 1_y) e† v_k†`.** -/
def gammaToks (g : (ℕ × Letter × ℕ) × NFCoupon) : List MTok :=
  bin (bin (bin (vState s R Q (Nr.path g.1.1)).2.2 [(1, R.dim g.1.2.1.1, 0)] 3)
    (slotTok (genEntry s Q g).2.2 ++ [(4, 0, 0)]) 2) ((vState s R Q (Nr.path (genEntry s Q g).1)).2.2 ++ [(4, 0, 0)]) 2

/-- **The identities of a generator**: the column of its coupon on `Z_n ++ [y] ++ bentW Z_k` is the reading of
`Γ_e` at `(b, a)` at the assignment `b ++ a.reverse`. -/
def gammaIds (g : (ℕ × Letter × ℕ) × NFCoupon) : List (List MTok × List MTok) :=
  (allAssign (dimsOf R.dim (genOut Nr g))).flatMap fun b => (allAssign (dimsOf R.dim (genIn s Q Nr g))).map fun a =>
    (rowToks (R.unitSlots (wdim R g.2.1) (flatOf (dimsOf R.dim g.2.1) (b ++ a.reverse))) g.2.2.1,
      entUV (R.unitSlots (wdim R (genOut Nr g))) (R.unitSlots (wdim R (genIn s Q Nr g))) (gammaToks s R Q Nr g)
        (flatOf (dimsOf R.dim (genOut Nr g)) b) (flatOf (dimsOf R.dim (genIn s Q Nr g)) a))

/-- **The identities of the completions**: `v_n† v_n = 1` for every name, and the identities of every generator. -/
def complIds : List (List MTok × List MTok) :=
  ((List.range (lay.nN + 1)).map fun n =>
    (bin ((vState s R Q (Nr.path n)).2.2 ++ [(4, 0, 0)]) (vState s R Q (Nr.path n)).2.2 2, [(1, dimC s n, 0)])) ++
  Nr.2.flatMap fun g => gammaIds s R Q Nr g ++ nfIds s lay R g.2

/-- **A list without repetitions**, as a check. -/
def distinctB {β : Type} [DecidableEq β] (l : List β) : Bool :=
  l.tails.all fun t => t.tail.all fun y => !decide (some y = t.head?)

/-- A list passing the distinctness check has no duplicates. -/
theorem nodup_of_distinctB {β : Type} [DecidableEq β] : ∀ {l : List β}, distinctB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [distinctB, List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_distinctB h.2⟩
    have := (List.all_eq_true.1 h.1) x hx
    simp at this

/-- Literal unit columns of a size. -/
def unitsB (n : ℕ) : Bool := (List.range n).all fun a => unitSlotB s (R.unitSlots n a) n a

/-- **The name roles are well formed and complete** (with the roles of the letters). -/
def complOK : Bool :=
  rolesOK s lay R && decide (Nr.path 0 = []) && distinctB (B.curs.map fun m => m.2.1) && ((List.range (lay.nN + 1)).all fun n => pathOK s R Q (Nr.path n) && decide ((vState s R Q (Nr.path n)).1 = n)) &&
  ((List.range (lay.nN + 1)).all fun n => (List.range R.letters.length).all fun x => [false, true].all fun b =>
    (List.range (s.eblk n (Q.rem (x, b))).length).all fun j => Nr.2.any fun g => decide (g.1 = (n, (x, b), j))) &&
  (Nr.2.all fun g => decide (g.1.1 ≤ lay.nN) && decide (g.1.2.1.1 < R.letters.length) &&
    decide (g.1.2.2 < (s.eblk g.1.1 (Q.rem g.1.2.1)).length) && decide ((genEntry s Q g).1 ≤ lay.nN) &&
    slotSizeB s (genEntry s Q g).2.2 (dimC s (genEntry s Q g).1) (dimC s g.1.1 * R.dim g.1.2.1.1) &&
    decide (g.2.1 = genOut Nr g ++ bentW (genIn s Q Nr g)) && nfOK s R g.2 &&
    unitsB s R (wdim R g.2.1) && unitsB s R (wdim R (genOut Nr g)) && unitsB s R (wdim R (genIn s Q Nr g)) &&
    (g.2.2.2.all fun t => vacInBank B true t.2.1 && vacInBank B false t.2.2 &&
      memE (remCodes Q (termWord t), remCodes Q g.2.1, t.1) s.catGens))

/-- **The further identities of the completions.** -/
def complOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if complOK s (rolesOf s) (pRolesOf s) lay (bankRolesOf s) (nRolesOf s) then
    complIds s (rolesOf s) (pRolesOf s) lay (nRolesOf s) else [badId]

variable (A : ℕ → FM)

/-- **The matrix of `Γ_e = (v_n ⊗ 1_y) e† v_k†`** of a generator. -/
def gammaMat (g : (ℕ × Letter × ℕ) × NFCoupon) : FM :=
  let mat := (evenAug s lay).mat A
  let Vn := vMat s R Q mat (Nr.path g.1.1)
  let Vk := vMat s R Q mat (Nr.path (genEntry s Q g).1)
  let dy := R.dim g.1.2.1.1
  let e := genEntry s Q g
  fmul (Vn.2.1 * dy) (dimC s e.1) Vk.2.1
    (fmul (Vn.2.1 * dy) (dimC s g.1.1 * dy) (dimC s e.1) (fkron Vn.2.1 (dimC s g.1.1) dy dy Vn.2.2 (fid dy))
      (fadj (dimC s e.1) (dimC s g.1.1 * dy) (mat e.2.2)))
    (fadj Vk.2.1 (dimC s e.1) Vk.2.2)

/-- **The laws of the completions** (for Theorem 42.1). -/
structure ComplLaws : Prop where
  path : ∀ n ≤ lay.nN, pathOK s R Q (Nr.path n) = true ∧ (vState s R Q (Nr.path n)).1 = n
  iso : ∀ n ≤ lay.nN, ∀ i < dimC s n, ∀ j < dimC s n,
    fmul (dimC s n) (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.1 (dimC s n)
      (fadj (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.1 (dimC s n)
        (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.2)
      (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.2 i j = if i = j then 1 else 0
  cover : ∀ n ≤ lay.nN, ∀ x < R.letters.length, ∀ b, ∀ j < (s.eblk n (Q.rem (x, b))).length,
    ∃ g ∈ Nr.2, g.1 = (n, (x, b), j)
  gen : ∀ g ∈ Nr.2, g.1.1 ≤ lay.nN ∧ g.1.2.1.1 < R.letters.length ∧ g.1.2.2 < (s.eblk g.1.1 (Q.rem g.1.2.1)).length ∧
    (genEntry s Q g).1 ≤ lay.nN ∧ g.2.1 = genOut Nr g ++ bentW (genIn s Q Nr g)
  value : ∀ g ∈ Nr.2, ∀ b a, Valid R.dim (genOut Nr g) b → Valid R.dim (genIn s Q Nr g) a →
    (evenAug s lay).mat A g.2.2.1 (flatOf (dimsOf R.dim g.2.1) (b ++ a.reverse)) 0 =
      gammaMat s R Q lay Nr A g (flatOf (dimsOf R.dim (genOut Nr g)) b) (flatOf (dimsOf R.dim (genIn s Q Nr g)) a)
  nat : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, ∀ sh, IsNaturalMap R.dim lay.P (passR s lay A R sh) (termWord t) g.2.1
    (fun y x => (evenAug s lay).mat A t.1 (flatOf (dimsOf R.dim g.2.1) y) (flatOf (dimsOf R.dim (termWord t)) x))
  dec : ∀ g ∈ Nr.2, ∀ a < wdim R g.2.1, (evenAug s lay).mat A g.2.2.1 a 0 =
    (g.2.2.2.map fun t => ∑ c ∈ range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
      (evenAug s lay).mat A t.1 a c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
        (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0).sum
  vac : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2,
    (∀ b, t.2.1 = some b → ∃ m ∈ B.curs, m.1 = true ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) ∧
    (∀ b, t.2.2 = some b → ∃ m ∈ B.curs, m.1 = false ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2)
  cat : ∀ g ∈ Nr.2, ∀ t ∈ g.2.2.2, (remCodes Q (termWord t), remCodes Q g.2.1, t.1) ∈ s.catGens
  pathZero : Nr.path 0 = []
  curLetters : (B.curs.map fun m => m.2.1).Nodup

variable {s R Q lay B Nr A}

/-- Along a passing path, the vector state token expression evaluates to the vector matrix of the
    path. -/
theorem ev_vState_path {path : List (Letter × ℕ)} (hpo : pathOK s R Q path = true) :
    Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (vState s R Q path).2.2
      ((vMat s R Q ((evenAug s lay).mat A) path).2.1, dimC s (vState s R Q path).1,
        (vMat s R Q ((evenAug s lay).mat A) path).2.2) := by
  have ev0 : Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols [(1, 1, 0)]
      (1, dimC s 0, fid 1) := (ev_id 1).congr (by simp [dimC, fOps])
  have := ev_vState (lay := lay) (A := A) path (0, 1, [(1, 1, 0)]) (fid 1) true hpo ev0
  have hd := (foldl_vMat_fst (s := s) (R := R) (Q := Q) (mat := (evenAug s lay).mat A) path (0, 1, fid 1)
    (0, 1, [(1, 1, 0)]) rfl rfl).2
  exact this.congr (Prod.ext hd.symm rfl)

/-- The vector matrix of a path has the dimension of its path word. -/
theorem vMat_dim (path : List (Letter × ℕ)) :
    (vMat s R Q ((evenAug s lay).mat A) path).2.1 = (dimsOf R.dim (pathWord path)).prod := by
  have hd := (foldl_vMat_fst (s := s) (R := R) (Q := Q) (mat := (evenAug s lay).mat A) path (0, 1, fid 1)
    (0, 1, [(1, 1, 0)]) rfl rfl).2
  show (path.foldl (vMStep s R Q ((evenAug s lay).mat A)) (0, 1, fid 1)).2.1 = _
  rw [hd, vState_dim]
  simp

/-- **The laws of the completions from their identities.** -/
theorem complLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A)
    (hok : complOK s R Q lay B Nr = true)
    (h : ∀ e ∈ complIds s R Q lay Nr, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    ComplLaws s R Q lay B Nr A := by
  simp only [complOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.any_eq_true,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨hR, hp0⟩, hdis⟩, hpath⟩, hcov⟩, hgen⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, -⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
        (r, c, (evenAug s lay).mat A k) := fun hk =>
    ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hk
  have unitsF : ∀ n, unitsB s R n = true → ∀ a < n, (evenAug s lay).rows (R.unitSlots n a) = n ∧
      (evenAug s lay).cols (R.unitSlots n a) = 1 ∧ (evenAug s lay).mat A (R.unitSlots n a) = unitCol n a := by
    intro n hn a ha
    simp only [unitsB, List.all_eq_true, List.mem_range] at hn
    exact unitSlot_aug hl (hn a ha)
  have evp : ∀ n ≤ lay.nN, Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols
      (vState s R Q (Nr.path n)).2.2 ((vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.1, dimC s n,
        (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.2) := by
    intro n hn
    obtain ⟨hpo, hend⟩ := hpath n (by omega)
    have := ev_vState_path (lay := lay) (A := A) hpo
    rwa [hend] at this
  have nfF : ∀ g ∈ Nr.2, g.2.2.2 ≠ [] ∧ (∀ a ∈ g.2.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows g.2.2.1 = wdim R g.2.1 ∧ (evenAug s lay).cols g.2.2.1 = 1) ∧
      (∀ t ∈ g.2.2.2, ((evenAug s lay).rows t.1 = wdim R g.2.1 ∧
        (evenAug s lay).cols t.1 = wdim R (termWord t)) ∧ vacOK s R t.2.1 = true ∧ vacOK s R t.2.2 = true) := by
    intro g hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h0⟩, -⟩, -⟩, -⟩, -⟩ := hgen g hg
    simp only [nfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h0
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h0
    refine ⟨h1, h2, slotSize_aug h3, fun t ht => ?_⟩
    obtain ⟨⟨h6, h7⟩, h8⟩ := h4 t ht
    exact ⟨slotSize_aug h6, h7, h8⟩
  have vacF : ∀ v : NFVac, vacOK s R v = true → (∀ b, v = some b → (evenAug s lay).rows b.2 = R.dim b.1.1 ∧
      (evenAug s lay).cols b.2 = 1) ∧ ∀ a ∈ vacWord v, a.1 < R.letters.length := by
    intro v hv
    rcases v with _ | b
    · refine ⟨fun _ hb => absurd hb (by simp), fun a ha => ?_⟩
      simp [vacWord] at ha
    · simp only [vacOK, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨fun b' hb => ?_, fun a ha => ?_⟩
      · cases hb; exact slotSize_aug hv.2
      · simp only [vacWord, Option.elim, List.mem_singleton] at ha
        subst ha; exact hv.1
  have memNF : ∀ g ∈ Nr.2, ∀ e ∈ nfIds s lay R g.2, e ∈ complIds s R Q lay Nr := fun g hg e he =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_append_right _ he⟩)
  refine ⟨fun n hn => hpath n (Nat.lt_succ_of_le hn), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp0, nodup_of_distinctB hdis⟩
  rotate_left 2
  · intro g hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hgen g hg
    exact ⟨h1, h2, h3, h4, h6⟩
  rotate_right 2
  · intro n hn i hi j hj
    have e := evp n hn
    have hm : (bin ((vState s R Q (Nr.path n)).2.2 ++ [(4, 0, 0)]) (vState s R Q (Nr.path n)).2.2 2,
        ([(1, dimC s n, 0)] : List MTok)) ∈ complIds s R Q lay Nr :=
      List.mem_append_left _ (List.mem_map.2 ⟨n, List.mem_range.2 (by omega), rfl⟩)
    have := pairAt_entry (Ev.mul (Ev.adj e) e rfl) (ev_id (dimC s n)) (h _ hm) i hi j hj
    simpa [fOps, fid, hi] using this
  · intro n hn x hx b j hj
    have := hcov n (by omega) x hx
    have h2 : ∀ j < (s.eblk n (Q.rem (x, b))).length, ∃ g ∈ Nr.2, g.1 = (n, (x, b), j) := by
      cases b
      · exact this.1
      · exact this.2
    exact h2 j hj
  · intro g hg b a hb ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, -⟩, -⟩, hk⟩, hsz⟩, hport⟩, hnf⟩, hS0⟩, hO0⟩, hI0⟩, -⟩ := hgen g hg
    have uS := unitsF _ hS0
    have uO := unitsF _ hO0
    have uI := unitsF _ hI0
    have hnf' := hnf
    simp only [nfOK, Bool.and_eq_true] at hnf'
    have hS := slotSize_aug (lay := lay) hnf'.1.1.2
    have en := evp _ hn
    have ek := evp _ hk
    have eE := sl (slotSize_aug (lay := lay) hsz)
    have eG := Ev.mul (Ev.mul (Ev.kron en (ev_id (R.dim g.1.2.1.1))) (Ev.adj eE) rfl) (Ev.adj ek) rfl
    have dO : (vMat s R Q ((evenAug s lay).mat A) (Nr.path g.1.1)).2.1 * R.dim g.1.2.1.1 = wdim R (genOut Nr g) := by
      rw [vMat_dim, wdim, genOut, dimsOf_append, List.prod_append]; simp [dimsOf]
    have dI : (vMat s R Q ((evenAug s lay).mat A) (Nr.path (genEntry s Q g).1)).2.1 = wdim R (genIn s Q Nr g) := by
      rw [vMat_dim]; rfl
    have eG' := eG.congr (y := (wdim R (genOut Nr g), wdim R (genIn s Q Nr g), _)) (by rw [← dO, ← dI])
    have hfb := flat_lt_of_valid hb
    have hfa := flat_lt_of_valid ha
    obtain ⟨Y, eY, -, vY⟩ := ev_entUV (uO _ hfb) (uI _ hfa) eG' hfb hfa
    have hv : Valid R.dim g.2.1 (b ++ a.reverse) := by rw [hport]; exact valid_append hb (valid_bentW ha)
    have hτ := flat_lt_of_valid hv
    have hm : (rowToks (R.unitSlots (wdim R g.2.1) (flatOf (dimsOf R.dim g.2.1) (b ++ a.reverse))) g.2.2.1,
        entUV (R.unitSlots (wdim R (genOut Nr g))) (R.unitSlots (wdim R (genIn s Q Nr g))) (gammaToks s R Q Nr g)
          (flatOf (dimsOf R.dim (genOut Nr g)) b) (flatOf (dimsOf R.dim (genIn s Q Nr g)) a)) ∈ complIds s R Q lay Nr :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_append_left _
        (List.mem_flatMap.2 ⟨b, mem_allAssign R.dim hb, List.mem_map.2 ⟨a, mem_allAssign R.dim ha, rfl⟩⟩)⟩)
    have := pairAt_entry (ev_rowToks (uS _ hτ) hS) eY (h _ hm) 0 zero_lt_one 0 zero_lt_one
    rw [row_entry (q := wdim R g.2.1) hτ _ 0 zero_lt_one, vY] at this
    rw [this]
    simp only [fOps, gammaMat]
  · intro g hg tm htm sh
    obtain ⟨-, hY, -, hT⟩ := nfF g hg
    obtain ⟨hJ, hvB, hvA⟩ := hT tm htm
    have hX : ∀ a ∈ termWord tm, a.1 < R.letters.length := by
      intro a ha
      simp only [termWord, List.mem_append] at ha
      rcases ha with ha | ha
      exacts [(vacF _ hvB).2 a ha, (vacF _ hvA).2 a ha]
    refine naturalMap_of_ids R.dim (R.slot sh) hP hu (termWord tm) g.2.1 (slotSizes_of_rolesOK hR hX sh)
      (slotSizes_of_rolesOK hR hY sh) hJ fun e he => h e (memNF g hg _ ?_)
    simp only [nfIds, List.mem_append]
    refine Or.inl (List.mem_flatMap.2 ⟨tm, htm, ?_⟩)
    cases sh
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ he
  · intro g hg a ha
    obtain ⟨hne, -, hS, hT⟩ := nfF g hg
    exact nfDec_of_ids R.dim hne hS (fun tm htm => (hT tm htm).1)
      (fun tm htm => ⟨(vacF _ (hT tm htm).2.1).1, (vacF _ (hT tm htm).2.2).1⟩)
      (fun e he => h e (memNF g hg _ (List.mem_append_right _ he))) a ha
  · intro g hg t ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hv⟩ := hgen g hg
    obtain ⟨⟨hB, hA⟩, -⟩ := hv t ht
    have conv : ∀ (sh : Bool) (v : NFVac), vacInBank B sh v = true → ∀ b, v = some b →
        ∃ m ∈ B.curs, m.1 = sh ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2 := by
      intro sh v hv b hb
      subst hb
      simp only [vacInBank, Option.elim, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨m, hm', ⟨h1, h2⟩, h3⟩ := hv
      exact ⟨m, hm', h1, h2, h3⟩
    exact ⟨conv true _ hB, conv false _ hA⟩
  · intro g hg t ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hv⟩ := hgen g hg
    exact mem_of_memE (hv t ht).2

end SymPlGH.Decision.Even.Cert
