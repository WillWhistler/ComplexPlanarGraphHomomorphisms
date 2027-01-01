module

public import SymPlGH.Decision.Even.CertMore
public import SymPlGH.Decision.Compile.Bal.Queries

/-!
# The parts of an even certificate and its shape

Section 42 and Theorem 42.2 with Section 43 and Theorem 45.2. An even certificate
lists (`EvenParts`):

* the remainders: the names `H_1, …, H_nN` first, then the old letters, with their dimensions (`dims`);
  the reference is `ℂ` (`kdim = 1`), there are no symmetric letters and no maps `b` (Section 42: Lemma 43.2
  with scalar coefficients, no symmetric letters, `R_i = H_i` called names, `H_0 = ℂ`, and only the
  identity maps `b`);
* the slots of its matrices (`mats`) and the slots of the literal identities acting on every code;
* for every remainder code `c` (`0` for `R₀`) and remainder `l` the blocks of a decomposition of `R_c R_l`
  into names (`eblocks`);
* the generators of the whole category (`catGens`), the old maps of Section 42;
* the layout, carried by the first further identity, and the numbers carried by the next further
  identities (the roles of the table, the entrance roles).

The queries of the word tests are computed (`queriesOf`): every word of an encoding is a tower
`1 ⊗ (1 ⊗ … 1)` of units, and for every pair of towers that the tests use the query lists the coherence
diagram `tower m → 1 ⊗ tower n` (Theorem 42.2: there are no symmetric generators needing the universal
list of Lemma 43.1, so the scalar blocks are tested against the coherence maps alone).

The shape (`EvenParts.shape`) carries, after the headers, the further identities `more` requires of it.
When `more` reads a shape only through its headers and its other fields (`HeadersOnly`; the identities of
Theorem 42.1 do, `headersOnly_moreOf`), the even checks of the shape reduce to the checks on its integer
data (`EvenParts.evenValid_shape`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Spaces SymPlGH.Decision.Even.Cert

/-! ### Towers of units and the coherence diagrams -/

/-- The right-nested tower `1 ⊗ (1 ⊗ … 1)` of `n + 1` units, in letter numbers. -/
def towerN : ℕ → Word ℕ
  | 0 => .empty
  | n + 1 => .tensor .empty (towerN n)

/-- The diagram `tower m → 1` by left unitors. -/
def collapseT : ℕ → UTm
  | 0 => .id .empty
  | m + 1 => .comp (.lu (towerN m)) (collapseT m)

/-- The diagram `1 → tower n` by inverse left unitors. -/
def buildT : ℕ → UTm
  | 0 => .id .empty
  | n + 1 => .comp (buildT n) (.luI (towerN n))

/-- **The coherence diagram** `tower m → 1 ⊗ tower n`. -/
def cohT (m n : ℕ) : UTm := .comp (collapseT m) (buildT (n + 1))

/-- The query of the pair `(tower m, 1 ⊗ tower n)` with its coherence diagram. -/
def cohQ (m n : ℕ) : List ℕ × List ℕ × List (List ℕ) :=
  (encW (towerN m), encW (towerN (n + 1)), [encT (cohT m n)])

/-- The number of letters of the word read from a flat code list at `nrem` remainders and no symmetric
letters: the codes `c` with `0 < c ≤ nrem`. -/
def lcount (nrem : ℕ) (l : List ℕ) : ℕ := (l.filter fun c => decide (c ≠ 0 ∧ c - 1 < nrem)).length

/-- **The queries of an even certificate**: the coherence diagram `1 → 1 ⊗ 1` for the range tests, and
for every generator the coherence diagram between the towers of its two words. -/
def queriesOf (nrem : ℕ) (gens : List (List ℕ × List ℕ × ℕ)) : List (List ℕ × List ℕ × List (List ℕ)) :=
  cohQ 0 0 :: gens.map fun g => cohQ (lcount nrem g.1) (lcount nrem g.2.1)

/-! ### The identities of Theorem 42.1 read a shape through its headers -/

section Headers

variable (s : Shape) (lay : EvenLayout) (ex₁ ex₂ : List (List MTok × List MTok))

/-- `idsOld` of the shape with extra identities `ex₁` is `idsOld` of the shape. -/
theorem idsOld_withME_self (o : ℕ) (l : List ℕ) :
    idsOld (withME s s.mats ex₁) lay o l = idsOld s lay o l := rfl

/-- The old letter identities do not depend on the extra identities. -/
theorem idsOld_withME (o : ℕ) (l : List ℕ) :
    idsOld (withME s s.mats ex₁) lay o l = idsOld (withME s s.mats ex₂) lay o l :=
  (idsOld_withME_self s lay ex₁ o l).trans (idsOld_withME_self s lay ex₂ o l).symm

/-- `idsChild` of the shape with extra identities `ex₁` is `idsChild` of the shape. -/
theorem idsChild_withME_self (k : ℕ) (l : List ℕ) :
    idsChild (withME s s.mats ex₁) lay k l = idsChild s lay k l := rfl

/-- The child identities do not depend on the extra identities. -/
theorem idsChild_withME (k : ℕ) (l : List ℕ) :
    idsChild (withME s s.mats ex₁) lay k l = idsChild (withME s s.mats ex₂) lay k l :=
  (idsChild_withME_self s lay ex₁ k l).trans (idsChild_withME_self s lay ex₂ k l).symm

/-- The fill identities do not depend on the extra identities. -/
theorem idsFill_withME : idsFill (withME s s.mats ex₁) lay = idsFill (withME s s.mats ex₂) lay := by
  funext l
  cases l with
  | nil => rfl
  | cons c l =>
    simp only [idsFill]
    split_ifs
    · exact idsChild_withME s lay ex₁ ex₂ _ _
    · exact idsOld_withME s lay ex₁ ex₂ _ _

/-- `preIds` of the shape with extra identities `ex₁` is `preIds` of the shape. -/
theorem preIds_withME_self :
    preIds (withME s s.mats ex₁) lay = preIds s lay := rfl

/-- The leading identities do not depend on the extra identities. -/
theorem preIds_withME : preIds (withME s s.mats ex₁) lay = preIds (withME s s.mats ex₂) lay :=
  (preIds_withME_self s lay ex₁).trans (preIds_withME_self s lay ex₂).symm

/-- `posIds` of the shape with extra identities `ex₁` is `posIds` of the shape. -/
theorem posIds_withME_self :
    posIds (withME s s.mats ex₁) lay = posIds s lay := rfl

/-- The positive identities do not depend on the extra identities. -/
theorem posIds_withME : posIds (withME s s.mats ex₁) lay = posIds (withME s s.mats ex₂) lay :=
  (posIds_withME_self s lay ex₁).trans (posIds_withME_self s lay ex₂).symm

/-- `base3` of the shape with extra identities `ex₁` is `base3` of the shape. -/
theorem base3_withME_self :
    base3 (withME s s.mats ex₁) lay = base3 s lay := rfl

/-- The third base index does not depend on the extra identities. -/
theorem base3_withME : base3 (withME s s.mats ex₁) lay = base3 (withME s s.mats ex₂) lay :=
  (base3_withME_self s lay ex₁).trans (base3_withME_self s lay ex₂).symm

/-- The unit slots `uq` do not depend on the extra identities. -/
theorem uq_withME : uq (withME s s.mats ex₁) lay = uq (withME s s.mats ex₂) lay := by
  funext a
  simp only [uq, unitP, base3_withME s lay ex₁ ex₂]

/-- The pair unit slots `uqq` do not depend on the extra identities. -/
theorem uqq_withME : uqq (withME s s.mats ex₁) lay = uqq (withME s s.mats ex₂) lay := by
  funext a
  simp only [uqq, unitPP, base3_withME s lay ex₁ ex₂]

/-- The role identities do not depend on the extra identities. -/
theorem roleIds_withME (R : EvenRoles) :
    roleIds (withME s s.mats ex₁) lay R = roleIds (withME s s.mats ex₂) lay R := by
  unfold roleIds
  rw [uq_withME s lay ex₁ ex₂, uqq_withME s lay ex₁ ex₂]

/-- `rolesOK` of the shape with extra identities `ex₁` is `rolesOK` of the shape. -/
theorem rolesOK_withME_self (R : EvenRoles) :
    rolesOK (withME s s.mats ex₁) lay R = rolesOK s lay R := rfl

/-- The role check does not depend on the extra identities. -/
theorem rolesOK_withME (R : EvenRoles) :
    rolesOK (withME s s.mats ex₁) lay R = rolesOK (withME s s.mats ex₂) lay R :=
  (rolesOK_withME_self s lay ex₁ R).trans (rolesOK_withME_self s lay ex₂ R).symm

/-- `evenCore` of the shape with extra identities `ex₁` is `evenCore` of the shape. -/
theorem evenCore_withME_self : evenCore (withME s s.mats ex₁) lay = evenCore s lay := rfl

end Headers

/-- **`more` reads a shape only through its first `n` further identities (its headers) and its fields
other than the further identities.** -/
def HeadersOnly (n : ℕ) (more : MoreIds) : Prop :=
  ∀ (c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) (hs ex : List (List MTok × List MTok)),
    hs.length = n → more c cc (withME s s.mats (hs ++ ex)) lay = more c cc (withME s s.mats hs) lay

/-- With at least two headers in front, the second header does not depend on the further
    identities. -/
theorem header2_withME (s : Shape) {hs : List (List MTok × List MTok)} (hn : 2 ≤ hs.length)
    (ex : List (List MTok × List MTok)) : header2 (withME s s.mats (hs ++ ex)) = header2 (withME s s.mats hs) := by
  unfold header2
  rw [show (withME s s.mats (hs ++ ex)).extra = hs ++ ex from rfl,
    show (withME s s.mats hs).extra = hs from rfl, List.getD_append _ _ _ _ (by omega)]

/-- **The identities of Theorem 42.1 read a shape only through its headers** (`moreOf`, at two or more
headers). -/
theorem headersOnly_moreOf {n : ℕ} (hn : 2 ≤ n) : HeadersOnly n moreOf := by
  intro c cc s lay hs ex hl
  have hR : rolesOf (withME s s.mats (hs ++ ex)) = rolesOf (withME s s.mats hs) := by
    unfold rolesOf; rw [header2_withME s (by omega) ex]
  unfold moreOf
  rw [hR, rolesOK_withME s lay (hs ++ ex) hs, roleIds_withME s lay (hs ++ ex) hs]

/-! ### The parts and the shape -/

/-- **The parts of an even certificate** (Section 42): the layout (the first header) and the numbers of
the further headers (the roles of the table, the entrance roles), the dimensions of the remainders (the
names first), the slots with their sizes and literals, the blocks of the decompositions, the generators of
the whole category and the slots of the actions of the reference. -/
structure EvenParts where
  lay : EvenLayout
  hdr : List ℕ
  dims : List ℕ
  mats : List (ℕ × ℕ × Option (List (List NumC)))
  eblocks : List (List (List (ℕ × List ℕ × ℕ)))
  catGens : List (List ℕ × List ℕ × ℕ)
  actL : List (List ℕ)
  actR : List (List ℕ)

namespace EvenParts

variable (D : EvenParts)

/-- The queries of the parts. -/
def queries : List (List ℕ × List ℕ × List (List ℕ)) := queriesOf D.dims.length D.catGens

/-- The headers: the layout, then the further header numbers. -/
def heads : List (List MTok × List MTok) :=
  headerPair (Encodable.encode D.lay) :: D.hdr.map headerPair

/-- There is one more head than header entries. -/
theorem length_heads : D.heads.length = D.hdr.length + 1 := by simp [heads]

/-- The shape of the parts with the further identities `ex`. -/
def shapeWith (ex : List (List MTok × List MTok)) : Shape :=
  (D.dims, 0, D.mats, [], [], [], D.eblocks, [], D.catGens, D.queries, ex, 1, D.actL, D.actR)

/-- The shape with the headers alone. -/
def shape₀ : Shape := D.shapeWith D.heads

/-- **The shape of an even certificate**: the headers, then the further identities that `more` requires of
the shape with the headers. -/
def shape (more : MoreIds) (c : SheetCode) (cc : Option CycCode) : Shape :=
  D.shapeWith (D.heads ++ more c cc D.shape₀ D.lay)

variable {more : MoreIds} {c : SheetCode} {cc : Option CycCode}

/-- The shape with given extra identities is the base shape with those identities. -/
theorem shapeWith_eq_withME (ex : List (List MTok × List MTok)) :
    D.shapeWith ex = withME D.shape₀ D.shape₀.mats ex := rfl

/-- When the further identities are only headers, the further checks of the shape are those of the
    base shape. -/
theorem more_shape (hm : HeadersOnly (D.hdr.length + 1) more) :
    more c cc (D.shape more c cc) D.lay = more c cc D.shape₀ D.lay := by
  show more c cc (D.shapeWith (D.heads ++ more c cc D.shape₀ D.lay)) D.lay = _
  rw [D.shapeWith_eq_withME]
  exact hm c cc D.shape₀ D.lay _ _ D.length_heads

/-- The shape with the heads followed by further identities stores the layout of the parts. -/
theorem layout_shapeWith (ex : List (List MTok × List MTok)) :
    (D.shapeWith (D.heads ++ ex)).layout EvenLayout = some D.lay :=
  Shape.layout_of_extra (l := D.hdr.map headerPair ++ ex) rfl

/-- The layout read from the shape with the heads is the layout of the parts. -/
theorem layOf_shapeWith (ex : List (List MTok × List MTok)) : layOf (D.shapeWith (D.heads ++ ex)) = D.lay := by
  simp [layOf, D.layout_shapeWith ex]

/-- The layout read from the shape is the listed layout. -/
theorem layOf_shape : layOf (D.shape more c cc) = D.lay := D.layOf_shapeWith _

/-- The core even check does not depend on the extra identities. -/
theorem evenCore_shapeWith (ex ex' : List (List MTok × List MTok)) :
    evenCore (D.shapeWith ex) D.lay = evenCore (D.shapeWith ex') D.lay :=
  (congrArg (evenCore · D.lay) (D.shapeWith_eq_withME ex)).trans
    ((evenCore_withME_self D.shape₀ D.lay ex).trans
      ((evenCore_withME_self D.shape₀ D.lay ex').symm.trans
        (congrArg (evenCore · D.lay) (D.shapeWith_eq_withME ex')).symm))

/-- **The even checks of the shape of an even certificate** from the checks on its integer data and the
number of labels of the cyclic datum. -/
theorem evenValid_shape (hm : HeadersOnly (D.hdr.length + 1) more) (h : evenCore D.shape₀ D.lay = true)
    (hcc : cycB cc D.lay = true) : evenValid more c cc (D.shape more c cc) = true := by
  have hl : ((D.shape more c cc).layout EvenLayout).isSome = true := by
    show ((D.shapeWith (D.heads ++ more c cc D.shape₀ D.lay)).layout EvenLayout).isSome = true
    rw [D.layout_shapeWith]; rfl
  have hc : evenCore (D.shape more c cc) D.lay = true := by
    show evenCore (D.shapeWith (D.heads ++ more c cc D.shape₀ D.lay)) D.lay = true
    rw [D.evenCore_shapeWith _ D.heads]; exact h
  have hm' : ((more c cc (D.shape more c cc) D.lay).all fun e => memE e (D.shape more c cc).extra) = true := by
    rw [D.more_shape hm, List.all_eq_true]
    intro e he
    simp only [memE, List.any_eq_true, decide_eq_true_eq]
    exact ⟨e, List.mem_append_right _ he, rfl⟩
  unfold evenValid evenValidAt
  rw [D.layOf_shape, hl, hc, hcc, hm']
  rfl

end EvenParts

end SymPlGH.Decision.Even.Exist
