module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreValues
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLabelSegment

/-!
# The identities of the nested fold of an island core from its readings

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37 and
that of the column of `J`; the readings at the local legs are positions and lists, whose fibres
are computed as for the word tables; for a word subdivision, Lemma 14.37), Lemma 14.36 (the word
tables), Lemma 14.36 (the direction fibres as fibres of
a label on the support), Lemma 14.37 (the enlarged recursion), with the quotient lemma of Lemma 12.4.

The blocks of the nested fold of an island core `cl ; U` (`coreBlkL`, `coreBlkC`, `coreBlkT`) read the readings of the
core through their fibres among the definitions of the fibres of the three label segments, the second segment holding
the readings of the cores (`DescLabels`). The data of the blocks are given here:

* at a leaf, at its root token `t`: the unions of the fibres of the values of its reading at which the finite table of
  the leaf is nonzero, has the representative, top label and twist of a direction, or has the output class
  (`coreLSup`, `coreLDir`, `coreLOut`, through `leafSupOf`, `leafDirOf`, `coreLeafOutOf`);
* at a local composite, named by the block `bf` of its first arm: the pairs of a fibre of its local reading and a
  direction of the node of `localPairs` and `localDirPairs` (`coreLocSup`, `coreLocDir`), at the token `tokOfBlock bf`
  of its reading;
* at a word subdivision: the label of its directions at the column among the direction labels of the second segment
  (`coreSLab`), with the codes of the labels of the directions (`coreDCode`);
* at a tensor product: the pairs of directions of the tensor table (`tensPairsOf`, `tensDirOf`, `coreDirOutLeft`).

The fibre of the value `a` of the reading at the token `t` is the definition `coreReadIdx t a`, after the fibres of the
first segment and of the earlier readings of the second; its relation is the domain where the reading has the value `a`
(`coreRead_fibre`). The facts of the readings come from the producers of the route:

* `CoreEvalTables`: the tests of the evaluator at the lifts, and its handles at the closure and local coupons and at
  the leaves as tables of the values of their readings (Section 14);
* `CoreReadPlaces`: the places of the readings of the core among the read descriptors and the direction descriptors of
  the second segment, with their labels;
* `CoreReadShapes`: the shapes of the readings at their tokens, with the lengths of the codes, the turn tuples and the
  output words;
* `CoreSegWordTables`: the word tables at the outer identities and at the word subdivisions (Section 14), and
  the reached output left blocks at the tensor products;
* `CoreOutputClasses`: the output classes at the leaves through a table of their values, and the identities of the
  output classes at the composites and the tensor products (Section 14);
* `CoreNative`: the facts of the pair test at the enlarged ports (Section 14).

From them the identities of the blocks hold at every visit of the walk of the core (`coreSegHyps_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr decoderExpr)
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open EvenProg (rootAt)

/-! ## The counts of the values of the readings and the codes of the shapes -/

section Counts

variable {r : ℕ}

/-- The value count of the first `i + 1` readings is that of the first `i` plus the number of
    values of reading `i`. -/
theorem valueCount_take_succ (rds : List (ℕ × List (Fin r))) {i : ℕ} (hi : i < rds.length) :
    valueCount (rds.take (i + 1)) = valueCount (rds.take i) + rds[i].2.length := by
  rw [List.take_add_one, valueCount_append, List.getElem?_eq_getElem hi]
  simp [valueCount]

/-- The value count of a prefix is at most the total. -/
theorem valueCount_take_le (rds : List (ℕ × List (Fin r))) (i : ℕ) :
    valueCount (rds.take i) ≤ valueCount rds := by
  conv_rhs => rw [← List.take_append_drop i rds]
  rw [valueCount_append]
  exact Nat.le_add_right _ _

/-- **The fibre of a value of a reading lies before the end of the fibres of the readings.** -/
theorem add_valueCount_take_lt (rds : List (ℕ × List (Fin r))) (b : ℕ) {i k : ℕ} (hi : i < rds.length)
    (hk : k < rds[i].2.length) : b + valueCount (rds.take i) + k < b + valueCount rds := by
  have h1 := valueCount_take_succ rds hi
  have h2 := valueCount_take_le rds (i + 1)
  omega

variable {n : ℕ} (readers : Fin n → ℕ) (d : ℕ) {Kmax Omax : ℕ}

/-- The codes of the values of a shape are the first numbers, when they are below `r`. -/
theorem map_val_shapeCodes {ξ : CoreShape Kmax Omax} (h : shapeCount readers d ξ ≤ r) :
    (shapeCodes readers d r ξ).map Fin.val = List.range (shapeCount readers d ξ) := by
  unfold shapeCodes
  rw [List.map_filterMap]
  refine (List.filterMap_congr rfl fun i hi => ?_).trans List.filterMap_some
  rw [List.mem_range] at hi
  simp [show i < r by omega]

/-- There are as many shape codes as the shape count. -/
theorem length_shapeCodes {ξ : CoreShape Kmax Omax} (h : shapeCount readers d ξ ≤ r) :
    (shapeCodes readers d r ξ).length = shapeCount readers d ξ := by
  rw [← List.length_map (f := Fin.val), map_val_shapeCodes readers d h, List.length_range]

/-- The `k`-th shape code has value `k`. -/
theorem val_getElem_shapeCodes {ξ : CoreShape Kmax Omax} (h : shapeCount readers d ξ ≤ r) {k : ℕ}
    (hk : k < (shapeCodes readers d r ξ).length) : ((shapeCodes readers d r ξ)[k] : ℕ) = k := by
  have e := congrArg (fun l => l[k]?) (map_val_shapeCodes readers d h)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at e
  rw [List.getElem?_range (by rw [← length_shapeCodes readers d h]; exact hk)] at e
  exact Option.some.inj e

end Counts

/-! ## The output pieces of a leaf -/

section LeafOut

variable {α Z : Type} {nC : ℕ}

open Classical in
/-- **The pieces of an output class of a leaf at a column**: at a column reached at its lift, the fibres of the values
of its reading at which its table of output classes has the class. -/
def coreLeafOutOf (okc : Prop) (vals : List α) (idx : α → ℕ) (outT : α → Option (Fin nC)) (K : Fin nC) :
    List (List ℕ) :=
  if okc then (vals.filter fun a => decide (outT a = some K)).map fun a => [idx a] else []

/-- **The output class of a leaf read through its pieces**: at a point of the domain whose reading lies in the values,
the union of the pieces of the class holds exactly when the column is reached and the table of the value has the
class. -/
theorem exists_coreLeafOutOf_iff (okc : Prop) (vals : List α) (idx : α → ℕ) (outT : α → Option (Fin nC))
    (K : Fin nC) (D : Z → Prop) (rdg : Z → α) (rel : ℕ → Z → Prop) (z : Z) (hz : D z) (hmem : rdg z ∈ vals)
    (hfib : ∀ a ∈ vals, rel (idx a) z ↔ D z ∧ rdg z = a) :
    (∃ js ∈ coreLeafOutOf okc vals idx outT K, ∀ j ∈ js, rel j z) ↔ okc ∧ outT (rdg z) = some K := by
  unfold coreLeafOutOf
  by_cases hok : okc
  · simp only [hok, ↓reduceIte]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨a, ⟨ha, hK⟩, rfl⟩, hj⟩
      obtain ⟨-, rfl⟩ := (hfib a ha).mp (hj _ (List.mem_singleton_self _))
      exact ⟨trivial, hK⟩
    · rintro ⟨-, hK⟩
      refine ⟨_, ⟨rdg z, ⟨hmem, hK⟩, rfl⟩, fun j hj => ?_⟩
      rw [List.mem_singleton] at hj
      rw [hj]
      exact (hfib _ hmem).mpr ⟨hz, rfl⟩
  · simp [hok]

/-- Membership in the leaf outputs of a core. -/
theorem mem_coreLeafOutOf {okc : Prop} {vals : List α} {idx : α → ℕ} {outT : α → Option (Fin nC)} {K : Fin nC}
    {js : List ℕ} (h : js ∈ coreLeafOutOf okc vals idx outT K) : ∃ a ∈ vals, js = [idx a] := by
  unfold coreLeafOutOf at h
  split_ifs at h
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := h
    exact ⟨a, ha, rfl⟩
  · exact absurd h List.not_mem_nil

end LeafOut

/-! ## The data of the blocks -/

section Data

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (readers : Fin n → ℕ) (d : ℕ)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  {r Kmax Omax : ℕ} (base : ℕ) (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax)

/-- **The fibre of the value `a` of the reading at the token `t`**: after the definitions before the fibres of the
second segment (`base`), the fibres of the values of the readings before the reading at `t`, and the code of the
value. -/
def coreReadIdx (t : ℕ) (a : CoreValue readers d) : ℕ :=
  base + valueCount (rdsK.take (posR t)) + valueCode readers d (ξ t) a

/-- **The reading at the token `t` is listed with the values of its shape**: the reading at its place has as many
values as the shape. -/
def CoreReadListed (t : ℕ) : Prop :=
  (rdsK[posR t]?).map (fun lv => lv.2.length) = some (shapeCount readers d (ξ t))

omit [Group H] in
/-- The reading index of a core value is in range. -/
theorem coreReadIdx_lt {t : ℕ} (ht : CoreReadListed readers d rdsK posR ξ t) {a : CoreValue readers d}
    (ha : a ∈ shapeValues readers d (ξ t)) : coreReadIdx readers d base rdsK posR ξ t a < base + valueCount rdsK := by
  unfold CoreReadListed at ht
  cases h : rdsK[posR t]? with
  | none => rw [h] at ht; exact absurd ht (by simp)
  | some lv =>
      rw [h, Option.map_some, Option.some.injEq] at ht
      obtain ⟨hi, hlv⟩ := List.getElem?_eq_some_iff.mp h
      unfold coreReadIdx
      refine add_valueCount_take_lt rdsK base hi ?_
      rw [hlv, ht]
      exact valueCode_lt readers d ha

/-- The top label of a node at its right lift at the codes of a value. -/
def coreLeafTop (c : CExpr S) (ρ : H) (a : CoreValue readers d) : R.Perms :=
  topCL Wk.code Wk.act Wk.inProgram Wk.outP c (a.1.take (nVars c)) ρ

/-- The second arm of a composite. -/
def coreSecondArm : CExpr S → CExpr S
  | .comp _ g => g
  | c => c

/-- The first arm of a composite. -/
def coreFirstArm : CExpr S → CExpr S
  | .comp f _ => f
  | c => c

/-- **The top label of the local coupon of a composite moved by the twist of the composite** at its right lift, at
the codes of a value (the top label of a composite is that of its node followed by this one, `topCL`). -/
def coreLocTop (c : CExpr S) (ρ : H) (a : CoreValue readers d) : R.Perms :=
  Wk.act (permTwist (Wk.outP (coreFirstArm c)) (Wk.outP (coreSecondArm c)) ρ)
    (coreLeafTop readers d Wk (coreFirstArm c) ρ a)

/-- **The twist of the left arm of a tensor product** at its lift, the left lift of the output of the right arm. -/
def coreTensTwist : CExpr S → H → H
  | .tensor f g, ρ => permTwist (Wk.inProgram f) (Wk.outP f) (permLift (Wk.outP g) ρ)
  | _, _ => 1

variable {nC : ℕ} (ok : H → Fin M.blocks → Prop)

open Classical in
/-- **The supports of the leaves**: at a leaf listed at its root token `t`, the unions of the fibres of the values of
its reading at which its table `phT` is nonzero at the column (`leafSupOf`); empty otherwise. -/
def coreLSup (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (c : CExpr S) (t off : ℕ)
    (ρ s : H) (col : Fin M.blocks) : List (List ℕ) :=
  if CoreReadListed readers d rdsK posR ξ t then
    leafSupOf Wk Ev (ok ρ col) (shapeValues readers d (ξ t)) (coreReadIdx readers d base rdsK posR ξ t)
      fun a => phT c off ρ s a col
  else []

open Classical in
/-- **The directions of the leaves**: at a leaf listed at its root token, the unions of the fibres of the values at
which its table has the representative, the node the top label and the label the label of the direction
(`leafDirOf`); empty otherwise. -/
def coreLDir (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (c : CExpr S) (t off : ℕ)
    (ρ s : H) (col : Fin M.blocks) (i : Fin (coreDirN Ev.P)) : List (List ℕ) :=
  if CoreReadListed readers d rdsK posR ξ t then
    leafDirOf Wk Ev (ok ρ col) (shapeValues readers d (ξ t)) (coreReadIdx readers d base rdsK posR ξ t)
      (fun a => phT c off ρ s a col) (coreLeafTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) i
  else []

open Classical in
/-- **The output classes of the leaves**: at a leaf listed at its root token, the unions of the fibres of the values
at which its table of output classes `outT` has the class (`coreLeafOutOf`); empty otherwise. -/
def coreLOut (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC)) (c : CExpr S) (t off : ℕ)
    (ρ _s : H) (col : Fin M.blocks) (K : Fin nC) : List (List ℕ) :=
  if CoreReadListed readers d rdsK posR ξ t then
    coreLeafOutOf (ok ρ col) (shapeValues readers d (ξ t)) (coreReadIdx readers d base rdsK posR ξ t)
      (fun a => outT c off ρ a col) K
  else []

variable (tokOfBlock : ℕ → ℕ) (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)

open Classical in
/-- **The supports of the local composites**: at a composite whose first arm has its block at `bf`, its
reading listed at the token `tokOfBlock bf`, the pairs of a fibre of the values of its reading and a direction of the
node at which the composite table of the table `lhT` of the local coupon is nonzero (`localPairs`); empty otherwise. -/
def coreLocSup (c : CExpr S) (off : ℕ) (ρ s : H) (bf : ℕ) (_col : Fin M.blocks) :
    List (ℕ × Fin (coreDirN Ev.P)) :=
  if CoreReadListed readers d rdsK posR ξ (tokOfBlock bf) then
    localPairs Ev.P (shapeValues readers d (ξ (tokOfBlock bf))) (coreReadIdx readers d base rdsK posR ξ (tokOfBlock bf))
      (lhT (coreFirstArm c) off ρ s) (coreLocTop readers d Wk c ρ) fun a => coreTwistOf Wk.code a.2.1
  else []

open Classical in
/-- **The directions of the local composites**: the pairs of `localDirPairs` at the reading listed at the
token `tokOfBlock bf`; empty otherwise. -/
def coreLocDir (c : CExpr S) (off : ℕ) (ρ s : H) (bf : ℕ) (_col : Fin M.blocks) (i : Fin (coreDirN Ev.P)) :
    List (ℕ × Fin (coreDirN Ev.P)) :=
  if CoreReadListed readers d rdsK posR ξ (tokOfBlock bf) then
    localDirPairs Ev.P (shapeValues readers d (ξ (tokOfBlock bf)))
      (coreReadIdx readers d base rdsK posR ξ (tokOfBlock bf))
      (lhT (coreFirstArm c) off ρ s) (coreLocTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) i
  else []

end Data

section Labels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) {r : ℕ}

variable (S H) in
/-- **The label of the directions of a word subdivision at a column** (Lemma 14.36): among the labels of the three
segments, after the labels of the first segment (`lenW`) and of the read descriptors of the second (`nR`), the
direction descriptor at `posD bf col`, `bf` the block of the first arm of the subdivision. -/
def coreSLab (lenW nR : ℕ) (posD : ℕ → Fin M.blocks → ℕ) (_c : CExpr S) (_off : ℕ) (_ρ _s : H) (bf : ℕ)
    (col : Fin M.blocks) : ℕ :=
  lenW + (nR + posD bf col)

/-- **The codes of the labels of the directions** in the labels: a label of a direction and the label off the
support, in the first `coreDirN + 1` codes. -/
def coreDCode (hdir : coreDirN Ev.P + 1 ≤ r) (i : Fin (coreDirN Ev.P)) : Fin r :=
  Fin.castLE hdir i.castSucc

end Labels

/-- A table has no variables. -/
theorem nVars_table {n : ℕ} {S : CouponSignature n} (l : ℕ) (s t : ℕ × Bool) :
    nVars (CExpr.table (S := S) l s t) = 0 := rfl

/-! ## The pieces of the leaves and of the local composites -/

section Pieces

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} {readers : Fin n → ℕ} {d N q : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) {α : Type}

/-- Every leaf support is the singleton `[idx a]` of some value `a`. -/
theorem mem_leafSupOf {okc : Prop} {vals : List α} {idx : α → ℕ} {leafT : α → Ev.P.Entry} {js : List ℕ}
    (h : js ∈ leafSupOf Wk Ev okc vals idx leafT) : ∃ a ∈ vals, js = [idx a] := by
  unfold leafSupOf at h
  split_ifs at h
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := h
    exact ⟨a, ha, rfl⟩
  · exact absurd h List.not_mem_nil

/-- Membership in the leaf directions. -/
theorem mem_leafDirOf {okc : Prop} {vals : List α} {idx : α → ℕ} {leafT : α → Ev.P.Entry}
    {leafTop leafTw : α → R.Perms} {i : Fin (coreDirN Ev.P)} {js : List ℕ}
    (h : js ∈ leafDirOf Wk Ev okc vals idx leafT leafTop leafTw i) : ∃ a ∈ vals, js = [idx a] := by
  unfold leafDirOf at h
  split_ifs at h
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := h
    exact ⟨a, ha, rfl⟩
  · exact absurd h List.not_mem_nil

/-- The first component of a local pair. -/
theorem fst_of_mem_localPairs {vals : List α} {idx : α → ℕ} {locT : α → Ev.P.LEntry} {locTop locTw : α → R.Perms}
    {x : ℕ × Fin (coreDirN Ev.P)} (h : x ∈ localPairs Ev.P vals idx locT locTop locTw) : ∃ a ∈ vals, x.1 = idx a := by
  obtain ⟨i', hx⟩ := mem_localPairs.mp h
  obtain ⟨a, ha, h1, -⟩ := mem_localDirPairs.mp hx
  exact ⟨a, ha, h1⟩

/-- The first component of a local direction pair. -/
theorem fst_of_mem_localDirPairs {vals : List α} {idx : α → ℕ} {locT : α → Ev.P.LEntry}
    {locTop locTw : α → R.Perms} {i' : Fin (coreDirN Ev.P)} {x : ℕ × Fin (coreDirN Ev.P)}
    (h : x ∈ localDirPairs Ev.P vals idx locT locTop locTw i') : ∃ a ∈ vals, x.1 = idx a := by
  obtain ⟨a, ha, h1, -⟩ := mem_localDirPairs.mp h
  exact ⟨a, ha, h1⟩

end Pieces

/-! ## The nodes met by the walk of an enlarged tree -/

section Nodes

variable {n : ℕ} {S : CouponSignature n} (localL stripL leafL : ℕ → Bool)

/-- **The nodes met by the walk of the enlarged tree of a core**: the nodes of the enlarged form (Lemma 14.37), the two
tensor products around the child of a word subdivision, the outer identities and the coupons of the first arms. -/
def CoreNodeOK (c : CExpr S) : Prop :=
  EnlargedC localL stripL leafL c ∨
    (∃ w₁ C w₂, c = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧ EnlargedC localL stripL leafL C) ∨
    (∃ C w₂, c = .tensor C (.identity w₂) ∧ EnlargedC localL stripL leafL C) ∨ (∃ w, c = .identity w) ∨
    ∃ l s t, c = .table l s t

variable {localL stripL leafL}

/-- An enlarged composite is not an identity. -/
theorem enlargedC_ne_identity {c : CExpr S} (h : EnlargedC localL stripL leafL c) (w : ℕ × Bool) :
    c ≠ .identity w := by
  cases h <;> exact nofun

/-- **A node of the enlarged form is read by the probe evaluator**: a leaf, a local composite, a word subdivision or a
tensor product, when no strip label is a local label. -/
theorem isEntryKind_of_enlargedC (hdisj : ∀ l, stripL l = true → localL l = false) {c : CExpr S}
    (h : EnlargedC localL stripL leafL c) : IsEntryKind (coreKind localL stripL leafL c) := by
  cases h with
  | node hl _ =>
      right; left
      simp [coreKind, hl]
  | @tensor f g hf hg =>
      right; right; right
      rcases coreKind_tensor localL stripL leafL f g with hk | hk | hk
      · exact hk
      · obtain ⟨w₁, C, w₂, rfl, rfl⟩ := coreKind_outer_shape localL stripL leafL hk
        exact absurd rfl (enlargedC_ne_identity hf w₁)
      · obtain ⟨w₂, rfl⟩ := coreKind_inner_shape localL stripL leafL hk
        exact absurd rfl (enlargedC_ne_identity hg w₂)
  | strip hl _ =>
      right; right; left
      simp [coreKind, hdisj _ hl, isStripC, hl]
  | leaf hl =>
      left
      simp [coreKind, hl]
  | decLeaf hl =>
      left
      simp [coreKind, isLeafC, decoderExpr, hl]

/-- An entry kind is not `none`. -/
theorem IsEntryKind.ne_none {k : CoreNodeKind} (h : IsEntryKind k) : k ≠ .none := by
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- **A local composite is a local coupon followed by a node.** -/
theorem coreKind_local_shape {f g : CExpr S} (hk : coreKind localL stripL leafL (.comp f g) = .local) :
    ∃ l s t, f = .table l s t ∧ localL l = true := by
  cases f with
  | table l s t =>
      refine ⟨l, s, t, rfl, ?_⟩
      by_contra h
      simp only [Bool.not_eq_true] at h
      simp only [coreKind, h, Bool.false_eq_true, ↓reduceIte] at hk
      split_ifs at hk
  | _ =>
      simp only [coreKind] at hk
      split_ifs at hk

/-- **The second arm of a local composite met by the walk is read by the probe evaluator.** -/
theorem CoreNodeOK.local_arm (hdisj : ∀ l, stripL l = true → localL l = false) {f g : CExpr S}
    (h : CoreNodeOK localL stripL leafL (.comp f g)) (hk : coreKind localL stripL leafL (.comp f g) = .local) :
    IsEntryKind (coreKind localL stripL leafL g) := by
  rcases h with h | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
  · cases h with
    | node _ hg => exact isEntryKind_of_enlargedC hdisj hg
    | strip hl _ =>
        simp [coreKind, hdisj _ hl, isStripC, hl] at hk
    | decLeaf hl =>
        simp [coreKind, isLeafC, decoderExpr, hl] at hk
  all_goals exact absurd h nofun

/-- **The arms of a tensor product of nodes met by the walk are read by the probe evaluator.** -/
theorem CoreNodeOK.tensor_arms (hdisj : ∀ l, stripL l = true → localL l = false) {f g : CExpr S}
    (h : CoreNodeOK localL stripL leafL (.tensor f g)) (hk : coreKind localL stripL leafL (.tensor f g) = .tensor) :
    IsEntryKind (coreKind localL stripL leafL f) ∧ IsEntryKind (coreKind localL stripL leafL g) := by
  rcases h with h | ⟨w₁, C, w₂, h, -⟩ | ⟨C, w₂, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
  · cases h with
    | tensor hf hg => exact ⟨isEntryKind_of_enlargedC hdisj hf, isEntryKind_of_enlargedC hdisj hg⟩
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    have e : coreKind localL stripL leafL (.tensor (.identity w₁) (.tensor C (.identity w₂))) = .outer := rfl
    rw [e] at hk
    cases hk
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    rw [coreKind_tensor_identity] at hk
    cases hk
  all_goals exact absurd h nofun

/-- **The arms of every tensor product met by the walk have kinds.** -/
theorem CoreNodeOK.tensor_kinds (hdisj : ∀ l, stripL l = true → localL l = false) {f g : CExpr S}
    (h : CoreNodeOK localL stripL leafL (.tensor f g)) :
    coreKind localL stripL leafL f ≠ .none ∧ coreKind localL stripL leafL g ≠ .none := by
  rcases h with h | ⟨w₁, C, w₂, h, hC⟩ | ⟨C, w₂, h, hC⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
  · cases h with
    | tensor hf hg =>
        exact ⟨(isEntryKind_of_enlargedC hdisj hf).ne_none, (isEntryKind_of_enlargedC hdisj hg).ne_none⟩
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    have e : coreKind localL stripL leafL (CExpr.identity (S := S) w₁) = .ident := rfl
    refine ⟨by rw [e]; decide, ?_⟩
    rw [coreKind_tensor_identity]
    decide
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    have e : coreKind localL stripL leafL (CExpr.identity (S := S) w₂) = .ident := rfl
    exact ⟨(isEntryKind_of_enlargedC hdisj hC).ne_none, by rw [e]; decide⟩
  all_goals exact absurd h nofun

/-- **The child of the tensor product inside a word subdivision met by the walk is read by the probe evaluator.** -/
theorem CoreNodeOK.inner_child (hdisj : ∀ l, stripL l = true → localL l = false) {C : CExpr S} {w : ℕ × Bool}
    (h : CoreNodeOK localL stripL leafL (.tensor C (.identity w))) :
    IsEntryKind (coreKind localL stripL leafL C) := by
  rcases h with h | ⟨w₁, C', w₂, h, -⟩ | ⟨C', w₂, h, hC⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
  · cases h with
    | tensor _ hg => exact absurd rfl (enlargedC_ne_identity hg w)
  · obtain ⟨-, h₂⟩ := CExpr.tensor.inj h
    exact absurd h₂.symm nofun
  · obtain ⟨rfl, -⟩ := CExpr.tensor.inj h
    exact isEntryKind_of_enlargedC hdisj hC
  all_goals exact absurd h nofun

end Nodes

/-! ## The visits of the walk of a core -/

section Visits

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (localL stripL leafL : ℕ → Bool) (nC : ℕ)
  (carries : Fin S.coupons → Bool)

/-- **The visits with their places are visits of the walk.** -/
theorem coreReached_of_at {p₀ p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) : CoreReached Wk leafL carries p₀.1 p.1 :=
  walkVisits_map carries (isLeafC leafL) (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
    (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) Prod.fst
    (node' := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (armCL' := CoreVisit.atCL Wk)
    (armCR' := CoreVisit.atCR Wk Ev leafL nC carries) (armTL' := CoreVisit.atTL Wk)
    (armTR' := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

variable {Wk Ev localL stripL leafL nC carries}

/-- **Every visit of the walk of a core meets a node of the enlarged tree** (Lemma 14.37), when the enlarged root is in
the enlarged form. -/
theorem coreNodeOK_of_reachedAt {v : CoreVisit.Of Wk}
    {cl U : CExpr S} (hU : EnlargedC localL stripL leafL U) {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    CoreNodeOK localL stripL leafL p.1.row.node := by
  induction h with
  | root => exact Or.inl hU
  | @compL p f g _ hc hni ih =>
      show CoreNodeOK localL stripL leafL f
      have ih' : CoreNodeOK localL stripL leafL (.comp f g) := hc ▸ ih
      rcases ih' with h | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
      · cases h with
        | node _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
        | strip _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
        | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hni
      all_goals exact absurd h nofun
  | @compR p f g _ hc hni ih =>
      show CoreNodeOK localL stripL leafL g
      have ih' : CoreNodeOK localL stripL leafL (.comp f g) := hc ▸ ih
      rcases ih' with h | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
      · cases h with
        | node _ hg => exact Or.inl hg
        | strip _ hC => exact Or.inr (Or.inl ⟨_, _, _, rfl, hC⟩)
        | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hni
      all_goals exact absurd h nofun
  | @tensorL p f g _ hc ih =>
      show CoreNodeOK localL stripL leafL f
      have ih' : CoreNodeOK localL stripL leafL (.tensor f g) := hc ▸ ih
      rcases ih' with h | ⟨w₁, C, w₂, h, -⟩ | ⟨C, w₂, h, hC⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
      · cases h with
        | tensor hf _ => exact Or.inl hf
      · obtain ⟨rfl, -⟩ := CExpr.tensor.inj h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · obtain ⟨rfl, -⟩ := CExpr.tensor.inj h
        exact Or.inl hC
      all_goals exact absurd h nofun
  | @tensorR p f g _ hc ih =>
      show CoreNodeOK localL stripL leafL g
      have ih' : CoreNodeOK localL stripL leafL (.tensor f g) := hc ▸ ih
      rcases ih' with h | ⟨w₁, C, w₂, h, hC⟩ | ⟨C, w₂, h, -⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
      · cases h with
        | tensor _ hg => exact Or.inl hg
      · obtain ⟨-, rfl⟩ := CExpr.tensor.inj h
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hC⟩))
      · obtain ⟨-, rfl⟩ := CExpr.tensor.inj h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      all_goals exact absurd h nofun

/-- **The codes of every visit of the walk of a core have the length of its variables**, when those of the core have
it. -/
theorem coreReachedAt_y_length {D : (Fin N → Fin q) → Prop} {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (h0 : ∀ z, D z → (v.row.y z).length = nVars (.comp cl U)) {tq β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    ∀ z, D z → (p.1.row.y z).length = nVars p.1.row.node := by
  induction h with
  | root =>
      intro z hz
      show ((v.row.y z).drop (nVars cl)).length = nVars U
      rw [List.length_drop, h0 z hz, EvenProg.nVars_comp]
      omega
  | @compL p f g _ hc _ ih =>
      intro z hz
      show ((p.1.row.y z).take (nVars f)).length = nVars f
      have := ih z hz
      rw [hc, EvenProg.nVars_comp] at this
      rw [List.length_take]
      omega
  | @compR p f g _ hc _ ih =>
      intro z hz
      show ((p.1.row.y z).drop (nVars f)).length = nVars g
      have := ih z hz
      rw [hc, EvenProg.nVars_comp] at this
      rw [List.length_drop]
      omega
  | @tensorL p f g _ hc ih =>
      intro z hz
      show ((p.1.row.y z).take (nVars f)).length = nVars f
      have := ih z hz
      rw [hc, EvenProg.nVars_tensor] at this
      rw [List.length_take]
      omega
  | @tensorR p f g _ hc ih =>
      intro z hz
      show ((p.1.row.y z).drop (nVars f)).length = nVars g
      have := ih z hz
      rw [hc, EvenProg.nVars_tensor] at this
      rw [List.length_drop]
      omega

omit [Group H] in
variable (Wk localL stripL leafL) in
/-- The output classes of the blocks are the family `oc` at every node with a kind. -/
theorem coreOcF_eq {oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop}
    (v : CoreVisit.Of Wk) (h : coreKind localL stripL leafL v.row.node ≠ .none) (col : Fin M.blocks)
    (K : Fin nC) (z : Fin N → Fin q) : CoreVisit.OcF Wk localL stripL leafL oc v col K z = oc v col K z := by
  unfold CoreVisit.OcF
  split
  · rename_i heq
    exact absurd heq h
  · rfl

end Visits

/-! ## The facts of the readings of a core -/

section Producers

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (closeL localL stripL leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool)
  (turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d))

/-- **The tables of the probe evaluator at the values of the readings** (Lemma 14.37; Section 14):
the evaluator at the lifts tests the local maps and the word subdivisions by the labels, and the leaves are
leaves of the evaluator; and on the domain the handle of a closure or local coupon and the handle of a leaf, at a
right lift, a label and a twist, are the tables `lhT`, `phT` at the node, its offset, its right lift and its twist, at
the values of their readings: the codes of the variables followed by the turn tuple (`turnsL`, `turnsProgram`), the code
of the label, and at a leaf the selected output word at the lifts. -/
structure CoreEvalTables (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) : Prop where
  hEvL : Ev.isLocal = isLocalC closeL localL
  hEvS : Ev.isStripP = isStripC stripL
  hleaf : ∀ c, coreKind localL stripL leafL c = .leaf → ProbeLeaf Ev.isLocal Ev.isStripP c
  hLH : ∀ z, D z → ∀ (c : CExpr S) (ys : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H),
    isLocalC closeL localL c = true → ys.length = nVars c →
      Ev.LH z c ys off ρ h s = lhT c off ρ s (ys ++ turnsL c off ρ z, (Wk.code h : ℕ), [])
  hPH : ∀ z, D z → ∀ (c : CExpr S) (ys : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (sv : (Wk.AL z).Sel) (col : Fin M.blocks), coreKind localL stripL leafL c = .leaf → ys.length = nVars c →
      Ev.PH z c ys off ρ h s sv col = phT c off ρ s (ys ++ turnsProgram c off ρ z, (Wk.code h : ℕ), (Wk.AL z).den sv) col

/-- **The places of the readings of a core among the labels** (the second segment of the labels of
Section 12 and Lemma 14.36): at every leaf and local composite of the walk of the core from `p₀`,
the read descriptor at the place `posR`
of the
token of its reading has the codes of the values of its shape and reads, on the domain, the code of the value of the
reading; at every word subdivision and column, the direction descriptor at the place `posD` reads, on the support,
the code of the label of the directions (`dirLabel`, Lemma 14.36). -/
structure CoreReadPlaces {Δ Θ : Type} {r Kmax Omax : ℕ} (ξ : ℕ → CoreShape Kmax Omax) (posR : ℕ → ℕ)
    (posD : ℕ → Fin M.blocks → ℕ) (tokOfBlock : ℕ → ℕ) (readL : List Δ) (valsR : Δ → List (Fin r))
    (labR : Δ → (Fin N → Fin q) → Fin r) (dirL : List Θ) (labD : Θ → (Fin N → Fin q) → Fin r)
    (hdir : coreDirN Ev.P + 1 ≤ r) (p₀ : CoreVisit.Of Wk × ℕ × ℕ) : Prop where
  hposLeaf : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf →
    ∃ dsc, readL[posR (rootAt tv w.row.node)]? = some dsc ∧
      valsR dsc = shapeCodes readers d r (ξ (rootAt tv w.row.node)) ∧
      ∀ z, D z → (labR dsc z : ℕ) = valueCode readers d (ξ (rootAt tv w.row.node))
        (coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z)
  hposLocal : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .local →
    ∃ dsc, readL[posR (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f))]? = some dsc ∧
      valsR dsc = shapeCodes readers d r (ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f))) ∧
      ∀ z, D z → (labR dsc z : ℕ) = valueCode readers d (ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f)))
        (coreLocalValue Wk.code w f (turnsL f w.row.off w.row.ρ z) z)
  hposD : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col,
    ∃ dsc, dirL[posD (coreArmBlock Wk Ev leafL nC carries st f) col]? = some dsc ∧
      ∀ z, CoreVisit.entryNZ Wk Ev ok D w col z → labD dsc z = Fin.castLE hdir (dirLabel Wk Ev w col z)

/-- **The shapes of the readings of a core at their tokens** (Lemma 14.36: the readings at the bounded legs): the codes
of the core have the length of its variables, and at every leaf and local composite of the walk of the core the shape
at the token of its reading has the number of its codes followed by its turn tuple and, at a leaf, the length of its
selected output word. -/
structure CoreReadShapes {Kmax Omax : ℕ} (ξ : ℕ → CoreShape Kmax Omax) (tokOfBlock : ℕ → ℕ)
    (v : CoreVisit.Of Wk) (cl U : CExpr S) (tq β : ℕ) : Prop where
  hlenY : ∀ z, D z → (v.row.y z).length = nVars (.comp cl U)
  hshapeLeaf : ∀ w tv st,
      CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf →
    ∃ (k : Fin (Kmax + 1)) (m : Fin (Omax + 1)), ξ (rootAt tv w.row.node) = .leaf k m ∧
      ∀ z, D z → (w.row.y z ++ turnsProgram w.row.node w.row.off w.row.ρ z).length = k ∧ ((Wk.AL z).den (w.sv z)).length = m
  hshapeLocal : ∀ w tv st f g,
      CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
    ∃ k : Fin (Kmax + 1), ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f)) = .local k ∧
      ∀ z, D z → ((w.row.y z).take (nVars f) ++ turnsL f w.row.off w.row.ρ z).length = k

/-- **The word tables at the nodes of a core** (Lemmas 14.36 and 14.37): at the outer identities the output
classes are the word tables at `idIdx`; at a word subdivision the word table at `wtIdx` at a reached column and a class
is the set of the tuples of the domain on the diagonal `dg` (the readings of the far and the dual letters agree) at
which the image of the column under the right outer word lies in the class at the lift of the child, and it is empty
off the reached columns; the images lie in classes, the representative of a class of a block lies in it, and the
tables lie before `Lb`. -/
structure CoreSegWordTables (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop)
    (rel : ℕ → (Fin N → Fin q) → Prop) (Lb : ℕ) (idIdx wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ)
    (repB : Fin nC → Fin M.blocks) (cls : H → Fin M.blocks → Option (Fin nC))
    (colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop) (p₀ : CoreVisit.Of Wk × ℕ × ℕ) : Prop where
  identLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K < Lb
  identO : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .ident → ∀ col K z,
    oc w col K z ↔ D z ∧ rel (idIdx w.row.node w.row.off w.row.ρ w.s col K) z
  stripLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .strip → wtIdx c off ρ s col K < Lb
  hwt : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col K z, ok w.row.ρ col →
    (rel (wtIdx (.comp f g) w.row.off w.row.ρ w.s col K) z ↔ D z ∧ dg w z ∧
      (colMap w z col).bind (cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) = some K)
  hwt0 : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col K z,
    rel (wtIdx (.comp f g) w.row.off w.row.ρ w.s col K) z → ok w.row.ρ col
  hcov : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z b, D z → ok w.row.ρ col →
    colMap w z col = some b →
      (cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ b).isSome
  hrep : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ b K,
    cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ b = some K →
      cls (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ (repB K) = some K

/-- **The output classes at the nodes of a core** (Lemma 14.36): at a leaf the output class at a column is read, at a
reached column, through the table `outT` of the value of its reading; the output class of a local composite or a word
subdivision is that of its second arm; at a tensor product it is the union over the classes `K'` of the image of the
column under the right arm of the class of the image of the representative of `K'` under the left arm. -/
structure CoreOutputClasses (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop)
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC)) (repO : Fin nC → Fin M.blocks)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) : Prop where
  leafO : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ col K z,
    oc w col K z ↔ D z ∧ ok w.row.ρ col ∧
      outT w.row.node w.row.off w.row.ρ (coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z) col =
        some K
  compO : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      (coreKind localL stripL leafL (.comp f g) = .local ∨ coreKind localL stripL leafL (.comp f g) = .strip) →
    ∀ col K z, oc w col K z ↔ D z ∧ oc (CoreVisit.armCR Wk w f g) col K z
  tensO : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .tensor f g →
    ∀ col K z, oc w col K z ↔ D z ∧ ∃ K', oc (CoreVisit.armTR Wk w f g) col K' z ∧
      oc (CoreVisit.armTL Wk w f g) (repO K') K z

end Producers

/-! ## The fibres of the readings of a core -/

section Fibres

variable {n : ℕ} {readers : Fin n → ℕ} {d : ℕ}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (W F : LabelSegment bits q r arity)
  (Kd : DescLabels bits q r arity eΔ eΘ) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context)
  {Kmax Omax : ℕ}

/-- **The fibres of the second segment end before the definitions of the fibres of the three segments end.** -/
theorem secondFibreBase_add_valueCount_le (K : LabelSegment bits q r arity) :
    (secondFibreBaseProgram W).run x + valueCount (K.rdsProgram.run x) ≤ (fibreDefs id (labelsRds W K F x)).length := by
  rw [length_fibreDefs_labels]
  simp only [labelsFibreLenProgram, EvenProg.addP_run, thirdFibreBaseProgram_run, secondFibreBaseProgram_run, valueCountProgram_run]
  omega

/-- **A read descriptor with the codes of the values of its shape is listed with them** in the readings of the
segment of the descriptors. -/
theorem coreReadListed_of {posR : ℕ → ℕ} {ξ : ℕ → CoreShape Kmax Omax} {t : ℕ} {dsc : Δ}
    (hdsc : (Kd.readP.run x)[posR t]? = some dsc) (hvals : Kd.valsProgram.run dsc = shapeCodes readers d r (ξ t))
    (hcount : shapeCount readers d (ξ t) ≤ r) : CoreReadListed readers d (Kd.segment.rdsProgram.run x) posR ξ t := by
  unfold CoreReadListed
  rw [Kd.segment_rdsP_run, List.getElem?_mapIdx, hdsc]
  simp only [Option.map_some, hvals, length_shapeCodes readers d hcount]

/-- **The relation of the fibre of a value of a reading of a core** (Section 12): among the definitions of a fold
starting with the fibres of the readings of the three segments, the fibre of the value `a` of the read descriptor at
the place `i` of the second segment, whose values are those of its shape and whose label is the code of the value of a
reading `vl` lying in the values of the shape on the domain, is the domain where `vl` has the value `a`. -/
theorem coreRead_fibre {pre : FoldDefs r} (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    {ξ : CoreShape Kmax Omax} (hcount : shapeCount readers d ξ ≤ r) {i : ℕ} {dsc : Δ}
    (hdsc : (Kd.readP.run x)[i]? = some dsc) (hvals : Kd.valsProgram.run dsc = shapeCodes readers d r ξ)
    (vl : (Fin (arity x) → Fin q) → CoreValue readers d)
    (hlab : ∀ z, D x z → (Kd.labR x dsc z : ℕ) = valueCode readers d ξ (vl z))
    (hmem : ∀ z, D x z → vl z ∈ shapeValues readers d ξ) {a : CoreValue readers d} (ha : a ∈ shapeValues readers d ξ)
    (z : Fin (arity x) → Fin q) :
    FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
        ((secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take i) + valueCode readers d ξ a) z ↔
      D x z ∧ vl z = a := by
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hdsc
  have hk : valueCode readers d ξ a < (Kd.valsProgram.run (Kd.readP.run x)[i]).length := by
    rw [hget, hvals, length_shapeCodes readers d hcount]
    exact valueCode_lt readers d ha
  have hlt : (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take i) + valueCode readers d ξ a <
      (fibreDefs id (labelsRds W Kd.segment F x)).length := by
    have hK : i < (Kd.segment.rdsProgram.run x).length := by
      rw [Kd.segment_rdsP_run, List.length_mapIdx]
      exact hi
    have hK2 : valueCode readers d ξ a < ((Kd.segment.rdsProgram.run x)[i]).2.length := by
      simp only [Kd.segment_rdsP_run, List.getElem_mapIdx]
      exact hk
    have h1 := add_valueCount_take_lt (Kd.segment.rdsProgram.run x) ((secondFibreBaseProgram W).run x) hK hK2
    have h2 := secondFibreBase_add_valueCount_le W F x Kd.segment
    omega
  have hv : ∀ (l : List (Fin r)), l = shapeCodes readers d r ξ → ∀ hk' : valueCode readers d ξ a < l.length,
      (l[valueCode readers d ξ a] : ℕ) = valueCode readers d ξ a := by
    rintro l rfl hk'
    exact val_getElem_shapeCodes readers d hcount hk'
  rw [← hrest, foldRel_append_of_lt (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) _ rest hlt,
    ← Kd.fibreIdx_read W F x hi (valueCode readers d ξ a), Kd.rel_fibre_read W F D x _ hi hk z, Fin.ext_iff,
    hv _ (by rw [hget, hvals]) hk]
  simp only [hget]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, valueCode_inj readers d (hmem z hz) (by rw [← hlab z hz, h])⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨hz, hlab z hz⟩

end Fibres

/-! ## The identities of the nested fold of a core -/

section Route

variable {n : ℕ} {S : CouponSignature n} (localL stripL leafL : ℕ → Bool) in
/-- The tensor product of the left outer identity of a word subdivision and the rest has the kind `outer`. -/
theorem coreKind_outer (w₁ : ℕ × Bool) (C : CExpr S) (w₂ : ℕ × Bool) :
    coreKind localL stripL leafL (.tensor (.identity w₁) (.tensor C (.identity w₂))) = .outer := rfl

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

/-- **The identities of the blocks of the nested fold of an island core** (Lemma 14.36: the support of the
enlarged root row, at the nodes of the enlarged tree of Lemma 14.37; at the local composites and the tensor
products, at the word subdivisions with Lemma 14.37, the finite tables at the leaves, Lemma 14.36 at the output
classes and the outer identities, Lemma 14.36 at the directions), at every visit of the walk from the enlarged root `U`
of the core `cl; U` at its first token `tq` and first definition `β`, with the data of this file, for the relations of
a fold whose definitions start with the fibres of the readings of the three segments of the labels, the fibres before
`Lb`. The facts: the tables of the probe evaluator (`CoreEvalTables`), the places and the shapes of the readings
(`CoreReadPlaces`, `CoreReadShapes`), the facts of the pair test (`CoreNative`), the word tables
(`CoreSegWordTables`), the output classes (`CoreOutputClasses`) and the reached output left blocks at the tensor
products of the kind of a tensor product (`hreach`); the enlarged root is in the enlarged form and no strip label is a
closure or local label. -/
theorem coreSegHyps_route (W F : LabelSegment bits q r arity) (Kd : DescLabels bits q r arity eΔ eΘ)
    (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context) (pre : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre) {Lb : ℕ}
    (hLb : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ Lb)
    (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : H → Fin M.blocks → Prop) (closeL localL stripL leafL : ℕ → Bool) {nC : ℕ} (carries : Fin S.coupons → Bool)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    (v : CoreVisit.Of Wk) (cl U : CExpr S) (tq β : ℕ)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) (hU : EnlargedC localL stripL leafL U)
    {Kmax Omax : ℕ} (ξ : ℕ → CoreShape Kmax Omax) (posR : ℕ → ℕ) (posD : ℕ → Fin M.blocks → ℕ)
    (tokOfBlock : ℕ → ℕ) (hdir : coreDirN Ev.P + 1 ≤ r)
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (turnsL turnsProgram : CExpr S → ℕ → H → (Fin (arity x) → Fin q) → List (Fin d))
    (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry)
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC))
    (idIdx wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ) (repB repO : Fin nC → Fin M.blocks)
    {op : Fin q → Fin q → Fin q → Fin q} {cls : H → Fin M.blocks → Option (Fin nC)}
    {colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop}
    (HE : CoreEvalTables Wk Ev (D x) closeL localL stripL leafL turnsL turnsProgram lhT phT)
    (HP : CoreReadPlaces Wk Ev ok (D x) localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock
      (Kd.readP.run x) Kd.valsProgram.run (Kd.labR x) (Kd.dirP.run x) (Kd.labD x) hdir (CoreVisit.armCR Wk v cl U, tq, β))
    (HS : CoreReadShapes Wk Ev (D x) localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (Hn : CoreNative Wk Ev ok (D x) localL stripL leafL carries op cls colMap dg (CoreVisit.armCR Wk v cl U))
    (HW : CoreSegWordTables Wk Ev ok (D x) localL stripL leafL nC carries oc
      (FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre) Lb idIdx wtIdx repB cls colMap dg
      (CoreVisit.armCR Wk v cl U, tq, β))
    (HO : CoreOutputClasses Wk Ev ok (D x) localL stripL leafL nC carries turnsProgram oc outT repO
      (CoreVisit.armCR Wk v cl U, tq, β))
    (hreach : ∀ w tv st f g,
      CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .tensor f g → coreKind localL stripL leafL (.tensor f g) = .tensor → ∀ col z g₂ r',
        ok w.row.ρ col → D x z → CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f g) z col = some (some (g₂, r')) →
          ok (permLift (Wk.outP g) w.row.ρ) (Ev.P.outLeft r')) :
    CoreSegHyps Wk Ev ok (D x) localL stripL leafL oc carries (labelsLab W Kd.segment F x)
      (coreLSup readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok phT)
      (coreLDir readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok phT)
      (coreLOut readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ ok outT) idIdx
      (coreLocSup readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT)
      (coreLocDir readers d Wk Ev ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ tokOfBlock lhT) wtIdx repB
      (coreSLab S H (W.lenP.run x) (Kd.readP.run x).length posD) (coreDCode Wk Ev hdir)
      (fun c _ ρ _ => tensPairsOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ)))
      (fun c _ ρ _ => tensDirOf Ev.P (Wk.act (coreTensTwist readers d Wk c ρ))) (coreDirOutLeft Ev.P) repO Lb
      (FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre)
      (CoreVisit.armCR Wk v cl U, tq, β) := by
  have hdisj' : ∀ l, stripL l = true → localL l = false := fun l h => (hdisj l h).2
  have hB : (secondFibreBaseProgram W).run x + valueCount (Kd.segment.rdsProgram.run x) ≤ Lb :=
    le_trans (secondFibreBase_add_valueCount_le W F x Kd.segment) hLb
  refine
    { leafLt := ?_, leafS := ?_, identLt := HW.identLt, identO := ?_, localLt := ?_, localS := ?_,
      stripLt := HW.stripLt, stripS := ?_, tensS := ?_, tensO := ?_, innerChild := ?_ }
  -- the fibres of the leaves lie before `Lb`
  · intro c t off ρ s _
    refine ⟨fun col js hjs j hj => ?_, fun col r' js hjs j hj => ?_, fun col K js hjs j hj => ?_⟩
    · unfold coreLSup at hjs
      split_ifs at hjs with hl
      · obtain ⟨a, ha, rfl⟩ := mem_leafSupOf Wk Ev hjs
        rw [List.mem_singleton] at hj
        rw [hj]
        exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hl ha) hB
      · exact absurd hjs List.not_mem_nil
    · unfold coreLDir at hjs
      split_ifs at hjs with hl
      · obtain ⟨a, ha, rfl⟩ := mem_leafDirOf Wk Ev hjs
        rw [List.mem_singleton] at hj
        rw [hj]
        exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hl ha) hB
      · exact absurd hjs List.not_mem_nil
    · unfold coreLOut at hjs
      split_ifs at hjs with hl
      · obtain ⟨a, ha, rfl⟩ := mem_coreLeafOutOf hjs
        rw [List.mem_singleton] at hj
        rw [hj]
        exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hl ha) hB
      · exact absurd hjs List.not_mem_nil
  -- the leaves
  · intro w tv st hv hk col z
    obtain ⟨dsc, hdsc, hvals, hlab⟩ := HP.hposLeaf w tv st hv hk
    obtain ⟨km, mm, hξ, hlen⟩ := HS.hshapeLeaf w tv st hv hk
    have hy : ∀ z, D x z → (w.row.y z).length = nVars w.row.node := coreReachedAt_y_length HS.hlenY hv
    have hlist := coreReadListed_of Kd x hdsc hvals (hcount _)
    have hmem : ∀ z, D x z → coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z ∈
        shapeValues readers d (ξ (rootAt tv w.row.node)) := fun z hz => by
      rw [hξ]
      exact coreLeafValue_mem Wk.code w _ z km mm (hlen z hz).1 (hlen z hz).2
    have hfib : ∀ a ∈ shapeValues readers d (ξ (rootAt tv w.row.node)), ∀ z,
        FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
          (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ (rootAt tv w.row.node)
            a) z ↔
        D x z ∧ coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z = a :=
      fun a ha z => coreRead_fibre W F Kd D x hpre (hcount _) hdsc hvals _ hlab hmem ha z
    have hE := leafS_of_eval Wk Ev ok (D x) localL stripL leafL w hk (HE.hleaf w.row.node hk)
      (shapeValues readers d (ξ (rootAt tv w.row.node)))
      (fun z => coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z)
      (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ (rootAt tv w.row.node))
      (phT w.row.node w.row.off w.row.ρ w.s) (coreLeafTop readers d Wk w.row.node w.row.ρ)
      (fun a => coreTwistOf Wk.code a.2.1)
      (fun z hz col => HE.hPH z hz w.row.node (w.row.y z) w.row.off w.row.ρ (w.tw z) w.s (w.sv z) col hk (hy z hz))
      (fun z hz => by simp only [CoreVisit.topOf, coreLeafTop, coreLeafValue, List.take_left' (hy z hz)])
      (fun z _ => (coreTwistOf_code Wk.code (w.tw z)).symm) hmem _ hfib
    refine ⟨?_, fun r' => ?_, fun K => ?_⟩
    · rw [hE.1 col z]
      simp only [coreLSup, ite_eq_left hlist]
    · rw [hE.2 col r' z]
      simp only [coreLDir, ite_eq_left hlist]
    · rw [coreOcF_eq Wk localL stripL leafL w (by rw [hk]; decide) col K z, HO.leafO w tv st hv hk col K z]
      simp only [coreLOut, ite_eq_left hlist]
      constructor
      · rintro ⟨hz, hok, hK⟩
        exact ⟨hz, (exists_coreLeafOutOf_iff _ _ _ _ K (D x) _ _ z hz (hmem z hz)
          fun a ha => hfib a ha z).mpr ⟨hok, hK⟩⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, (exists_coreLeafOutOf_iff _ _ _ _ K (D x) _ _ z hz (hmem z hz) fun a ha => hfib a ha z).mp h⟩
  -- the outer identities
  · intro w tv st hv hk col K z
    rw [coreOcF_eq Wk localL stripL leafL w (by rw [hk]; decide) col K z]
    exact HW.identO w tv st hv hk col K z
  -- the fibres of the local composites lie before `Lb`
  · intro c off ρ s bf col _
    refine ⟨fun y hy => ?_, fun r' y hy => ?_⟩
    · unfold coreLocSup at hy
      split_ifs at hy with hl
      · obtain ⟨a, ha, h1⟩ := fst_of_mem_localPairs Wk Ev hy
        rw [h1]
        exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hl ha) hB
      · exact absurd hy List.not_mem_nil
    · unfold coreLocDir at hy
      split_ifs at hy with hl
      · obtain ⟨a, ha, h1⟩ := fst_of_mem_localDirPairs Wk Ev hy
        rw [h1]
        exact lt_of_lt_of_le (coreReadIdx_lt readers d _ _ posR ξ hl ha) hB
      · exact absurd hy List.not_mem_nil
  -- the local composites
  · intro w tv st f g hv hc hk col z
    obtain ⟨l, s', t', rfl, hl⟩ := coreKind_local_shape hk
    obtain ⟨dsc, hdsc, hvals, hlab⟩ := HP.hposLocal w tv st _ g hv hc hk
    obtain ⟨km, hξ, hlen⟩ := HS.hshapeLocal w tv st _ g hv hc hk
    have hlist := coreReadListed_of Kd x hdsc hvals (hcount _)
    have hmem : ∀ z, D x z →
        coreLocalValue Wk.code w (.table l s' t') (turnsL (.table l s' t') w.row.off w.row.ρ z) z ∈
          shapeValues readers d (ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st (.table l s' t')))) :=
        fun z hz => by
      rw [hξ]
      exact coreLocalValue_mem Wk.code w _ _ z km (hlen z hz)
    have hfib : ∀ a ∈ shapeValues readers d (ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st (.table l s' t')))),
        ∀ z, FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
          (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ
            (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st (.table l s' t'))) a) z ↔
        D x z ∧ coreLocalValue Wk.code w (.table l s' t') (turnsL (.table l s' t') w.row.off w.row.ρ z) z = a :=
      fun a ha z => coreRead_fibre W F Kd D x hpre (hcount _) hdsc hvals _ hlab hmem ha z
    have hok0 : CoreNodeOK localL stripL leafL w.row.node := coreNodeOK_of_reachedAt hU hv
    rw [hc] at hok0
    have hkg := hok0.local_arm hdisj' hk
    have hloc : Ev.isLocal (.table l s' t') = true := by
      rw [HE.hEvL]
      simp [isLocalC, hl]
    have hE := localS_of_eval Wk Ev ok (D x) localL stripL leafL w (.table l s' t') g hc hk hloc hkg
      (shapeValues readers d (ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st (.table l s' t')))))
      (fun z => coreLocalValue Wk.code w (.table l s' t') (turnsL (.table l s' t') w.row.off w.row.ρ z) z)
      (coreReadIdx readers d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) posR ξ
        (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st (.table l s' t'))))
      (lhT (.table l s' t') w.row.off w.row.ρ w.s) (coreLocTop readers d Wk (.comp (.table l s' t') g) w.row.ρ)
      (fun a => coreTwistOf Wk.code a.2.1)
      (fun z hz => HE.hLH z hz _ _ w.row.off w.row.ρ (w.tw z) w.s (by simp [isLocalC, hl]) (by simp [nVars_table]))
      (fun z _ => by simp [coreLocTop, coreLeafTop, coreFirstArm, coreSecondArm, coreLocalValue, nVars_table])
      (fun z _ => (coreTwistOf_code Wk.code (w.tw z)).symm) hmem _ hfib
    refine ⟨?_, fun r' => ?_, fun K => ?_⟩
    · rw [hE.1 col z]
      simp only [coreLocSup, ite_eq_left hlist, coreFirstArm]
    · rw [hE.2 col r' z]
      simp only [coreLocDir, ite_eq_left hlist, coreFirstArm]
    · rw [coreOcF_eq Wk localL stripL leafL w (by rw [hc, hk]; decide) col K z,
        coreOcF_eq Wk localL stripL leafL (CoreVisit.armCR Wk w _ g) hkg.ne_none col K z]
      exact HO.compO w tv st _ g hv hc (Or.inl hk) col K z
  -- the word subdivisions
  · intro w tv st f g hv hc hk col z
    have hv' : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w :=
      coreReached_of_at Wk Ev leafL nC carries hv
    refine ⟨?_, fun r' => ?_, fun K => ?_⟩
    · exact stripS_of_native Wk Ev ok (D x) localL stripL leafL carries repB Hn w f g hv' hc hk
        (wtIdx (.comp f g) w.row.off w.row.ρ w.s) (HW.hwt w tv st f g hv hc hk) (HW.hwt0 w tv st f g hv hc hk)
        (HW.hcov w tv st f g hv hc hk) (HW.hrep w tv st f g hv hc hk) col z
    · obtain ⟨dsc, hdsc, hlabD⟩ := HP.hposD w tv st f g hv hc hk col
      obtain ⟨hj, hgetD⟩ := List.getElem?_eq_some_iff.mp hdsc
      have hkv : coreKind localL stripL leafL w.row.node = .strip := by rw [hc]; exact hk
      have e := nzF_of_kind_entry Wk Ev ok (D x) localL stripL leafL w (Or.inr (Or.inr (Or.inl hkv)))
      have hlab : ∀ z, CoreVisit.entryNZ Wk Ev ok (D x) w col z →
          labelsLab W Kd.segment F x (coreSLab S H (W.lenP.run x) (Kd.readP.run x).length posD (.comp f g)
            w.row.off w.row.ρ w.s (coreArmBlock Wk Ev leafL nC carries st f) col) z =
            Fin.castLE hdir (dirLabel Wk Ev w col z) := by
        intro z hz
        show labelsLab W Kd.segment F x (W.lenP.run x + ((Kd.readP.run x).length +
          posD (coreArmBlock Wk Ev leafL nC carries st f) col)) z = _
        rw [labelsLab_second W Kd.segment F x (by rw [Kd.segment_lenP_run]; omega), Kd.segment_lab_dir x hj, hgetD]
        exact hlabD z hz
      rw [e.1, e.2, entryDir_iff]
      constructor
      · rintro ⟨hz, hd⟩
        exact ⟨hz, by rw [hlab z hz, hd, coreDCode]⟩
      · rintro ⟨hz, hd⟩
        refine ⟨hz, ?_⟩
        rw [hlab z hz] at hd
        exact Fin.castLE_injective hdir hd
    · obtain ⟨l, s', t', w₁, C, w₂, rfl, rfl⟩ := coreKind_strip_shape localL stripL leafL hk
      rw [coreOcF_eq Wk localL stripL leafL w (by rw [hc, hk]; decide) col K z,
        coreOcF_eq Wk localL stripL leafL (CoreVisit.armCR Wk w _ _)
          (ne_of_eq_of_ne (coreKind_outer localL stripL leafL w₁ C w₂) (by decide)) col K z]
      exact HO.compO w tv st _ _ hv hc (Or.inr hk) col K z
  -- the tensor products of nodes
  · intro w tv st f g hv hc hk col z
    have hok0 : CoreNodeOK localL stripL leafL w.row.node := coreNodeOK_of_reachedAt hU hv
    rw [hc] at hok0
    obtain ⟨hkf, hkg⟩ := hok0.tensor_arms hdisj' hk
    have hE := tensS_of_eval Wk Ev ok (D x) localL stripL leafL w f g hc hk hkf hkg (hreach w tv st f g hv hc hk)
    exact ⟨hE.1 col z, fun i'' => hE.2 col i'' z⟩
  -- the output classes of the tensor products
  · intro w tv st f g hv hc col K z
    have hok0 : CoreNodeOK localL stripL leafL w.row.node := coreNodeOK_of_reachedAt hU hv
    rw [hc] at hok0
    obtain ⟨hkf, hkg⟩ := hok0.tensor_kinds hdisj'
    have hkw : coreKind localL stripL leafL w.row.node ≠ .none := by
      rw [hc]
      rcases coreKind_tensor localL stripL leafL f g with h | h | h <;> rw [h] <;> decide
    rw [coreOcF_eq Wk localL stripL leafL w hkw col K z]
    simp only [coreOcF_eq Wk localL stripL leafL (CoreVisit.armTR Wk w f g) hkg,
      coreOcF_eq Wk localL stripL leafL (CoreVisit.armTL Wk w f g) hkf]
    exact HO.tensO w tv st f g hv hc col K z
  -- the child of the tensor product inside a word subdivision
  · intro w tv st C w' hv hc _
    have hok0 : CoreNodeOK localL stripL leafL w.row.node := coreNodeOK_of_reachedAt hU hv
    rw [hc] at hok0
    exact hok0.inner_child hdisj'

end Route

end SymPlGH.Evaluation.Odd.Record
