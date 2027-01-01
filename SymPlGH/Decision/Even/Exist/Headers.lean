module

public import SymPlGH.Decision.Even.CertComplComp
public import SymPlGH.Decision.Even.Exist.Parts

/-!
# The further identities of an even certificate read a shape through its headers

See Theorems 42.1 and 42.2 and Section 42. The further identities that the even checks
require (`moreQ`: those of Theorem 42.1, of the entrance, of the block maps, of the coupons, of the dual cubes, of
the banks, of the decoders of the unit, of `U_i = 0`, of the pieces, of the old generators and of the completions)
read a shape through its first nine further identities (the layout, the roles of the table, the entrance roles, the
coupon roles, the bank roles, the decoders of the unit, the piece roles, the cup roles and the name roles) and
through its other fields, never through the further identities after the ninth (`headersOnly_moreQ`). Reading a
shape only through its first `n` headers passes to more headers (`HeadersOnly.mono`). The shape of an even
certificate may therefore carry the identities required of the shape with its headers alone
(`EvenParts.evenValid_shape`).

Every check reads the shape through the sizes of its slots (`slotSizeB`), its literal unit columns (`unitSlotB`),
the unit columns of the interval calculation (`uq`, `uqq`), its dimensions, its decompositions and its generators.
Each of these reads, and then each check, is the same at two shapes that differ only in their further identities;
the equalities are carried from the reads to the checks by rewriting.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Spaces SymPlGH.Decision.Even.Cert

/-- **Reading a shape through its first `n` headers reads it through its first `k ≥ n` headers.** -/
theorem HeadersOnly.mono {n k : ℕ} {m : MoreIds} (h : HeadersOnly n m) (hnk : n ≤ k) : HeadersOnly k m := by
  intro c cc s lay hs ex hl
  have e1 := h c cc s lay (hs.take n) (hs.drop n ++ ex) (by simp; omega)
  have e2 := h c cc s lay (hs.take n) (hs.drop n) (by simp; omega)
  rw [← List.append_assoc, List.take_append_drop] at e1
  rw [List.take_append_drop] at e2
  rw [e1, e2]

section Headers

variable (s : Shape) (ex₁ ex₂ : List (List MTok × List MTok))

/-- Appending further identities does not change the extra identities at the indices of the header
    identities. -/
theorem getD_extra_withME {hs : List (List MTok × List MTok)} {k : ℕ} (hk : k < hs.length)
    (ex : List (List MTok × List MTok)) :
    (withME s s.mats (hs ++ ex)).extra.getD k ([], []) = (withME s s.mats hs).extra.getD k ([], []) := by
  rw [show (withME s s.mats (hs ++ ex)).extra = hs ++ ex from rfl, show (withME s s.mats hs).extra = hs from rfl,
    List.getD_append _ _ _ _ hk]

/-- With at least 3 header identities, appending further identities does not change header 3. -/
theorem header3_withME {hs : List (List MTok × List MTok)} (hn : 3 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header3 (withME s s.mats (hs ++ ex)) = header3 (withME s s.mats hs) := by
  unfold header3
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 4 header identities, appending further identities does not change header 4. -/
theorem header4_withME {hs : List (List MTok × List MTok)} (hn : 4 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header4 (withME s s.mats (hs ++ ex)) = header4 (withME s s.mats hs) := by
  unfold header4
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 5 header identities, appending further identities does not change header 5. -/
theorem header5_withME {hs : List (List MTok × List MTok)} (hn : 5 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header5 (withME s s.mats (hs ++ ex)) = header5 (withME s s.mats hs) := by
  unfold header5
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 6 header identities, appending further identities does not change header 6. -/
theorem header6_withME {hs : List (List MTok × List MTok)} (hn : 6 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header6 (withME s s.mats (hs ++ ex)) = header6 (withME s s.mats hs) := by
  unfold header6
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 7 header identities, appending further identities does not change header 7. -/
theorem header7_withME {hs : List (List MTok × List MTok)} (hn : 7 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header7 (withME s s.mats (hs ++ ex)) = header7 (withME s s.mats hs) := by
  unfold header7
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 8 header identities, appending further identities does not change header 8. -/
theorem header8_withME {hs : List (List MTok × List MTok)} (hn : 8 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header8 (withME s s.mats (hs ++ ex)) = header8 (withME s s.mats hs) := by
  unfold header8
  rw [getD_extra_withME s (by omega) ex]

/-- With at least 9 header identities, appending further identities does not change header 9. -/
theorem header9_withME {hs : List (List MTok × List MTok)} (hn : 9 ≤ hs.length) (ex : List (List MTok × List MTok)) :
    header9 (withME s s.mats (hs ++ ex)) = header9 (withME s s.mats hs) := by
  unfold header9
  rw [getD_extra_withME s (by omega) ex]

/-! ### The reads of a shape other than its further identities

Each read is stated as an equality of functions, so that one rewrite replaces all its occurrences, also under
binders and inside the instances of `decide`. -/

/-- `slotSizeB` of the shape with extra identities `ex₁` is `slotSizeB` of the shape. -/
theorem slotSizeB_withME_self : slotSizeB (withME s s.mats ex₁) = slotSizeB s := rfl

/-- `slotSizeB` does not depend on the extra identities of the shape. -/
theorem slotSizeB_withME : slotSizeB (withME s s.mats ex₁) = slotSizeB (withME s s.mats ex₂) :=
  (slotSizeB_withME_self s ex₁).trans (slotSizeB_withME_self s ex₂).symm

/-- `unitSlotB` of the shape with extra identities `ex₁` is `unitSlotB` of the shape. -/
theorem unitSlotB_withME_self : unitSlotB (withME s s.mats ex₁) = unitSlotB s := rfl

/-- `unitSlotB` does not depend on the extra identities of the shape. -/
theorem unitSlotB_withME : unitSlotB (withME s s.mats ex₁) = unitSlotB (withME s s.mats ex₂) :=
  (unitSlotB_withME_self s ex₁).trans (unitSlotB_withME_self s ex₂).symm

/-- `nrem` of the shape with extra identities `ex₁` is `nrem` of the shape. -/
theorem nrem_withME_self : (withME s s.mats ex₁).nrem = s.nrem := rfl

/-- `nrem` does not depend on the extra identities of the shape. -/
theorem nrem_withME : (withME s s.mats ex₁).nrem = (withME s s.mats ex₂).nrem :=
  (nrem_withME_self s ex₁).trans (nrem_withME_self s ex₂).symm

/-- `dim` of the shape with extra identities `ex₁` is `dim` of the shape. -/
theorem dim_withME_self : Shape.dim (withME s s.mats ex₁) = Shape.dim s := rfl

/-- `dim` does not depend on the extra identities of the shape. -/
theorem dim_withME : Shape.dim (withME s s.mats ex₁) = Shape.dim (withME s s.mats ex₂) :=
  (dim_withME_self s ex₁).trans (dim_withME_self s ex₂).symm

/-- `dimC` of the shape with extra identities `ex₁` is `dimC` of the shape. -/
theorem dimC_withME_self : dimC (withME s s.mats ex₁) = dimC s := rfl

/-- `dimC` does not depend on the extra identities of the shape. -/
theorem dimC_withME : dimC (withME s s.mats ex₁) = dimC (withME s s.mats ex₂) :=
  (dimC_withME_self s ex₁).trans (dimC_withME_self s ex₂).symm

/-- `eblk` of the shape with extra identities `ex₁` is `eblk` of the shape. -/
theorem eblk_withME_self : Shape.eblk (withME s s.mats ex₁) = Shape.eblk s := rfl

/-- `eblk` does not depend on the extra identities of the shape. -/
theorem eblk_withME : Shape.eblk (withME s s.mats ex₁) = Shape.eblk (withME s s.mats ex₂) :=
  (eblk_withME_self s ex₁).trans (eblk_withME_self s ex₂).symm

/-- `catGens` of the shape with extra identities `ex₁` is `catGens` of the shape. -/
theorem catGens_withME_self : (withME s s.mats ex₁).catGens = s.catGens := rfl

/-- `catGens` does not depend on the extra identities of the shape. -/
theorem catGens_withME : (withME s s.mats ex₁).catGens = (withME s s.mats ex₂).catGens :=
  (catGens_withME_self s ex₁).trans (catGens_withME_self s ex₂).symm

/-- `rolesOK` does not depend on the extra identities of the shape. -/
theorem rolesOK_withME' : rolesOK (withME s s.mats ex₁) = rolesOK (withME s s.mats ex₂) :=
  funext fun lay => funext fun R => (rolesOK_withME s lay ex₁ ex₂ R).trans rfl

/-- `uq` does not depend on the extra identities of the shape. -/
theorem uq_withME' : uq (withME s s.mats ex₁) = uq (withME s s.mats ex₂) :=
  funext fun lay => uq_withME s lay ex₁ ex₂

/-- `uqq` does not depend on the extra identities of the shape. -/
theorem uqq_withME' : uqq (withME s s.mats ex₁) = uqq (withME s s.mats ex₂) :=
  funext fun lay => uqq_withME s lay ex₁ ex₂

/-! ### The entrance -/

/-- `strOK` does not depend on the extra identities of the shape. -/
theorem strOK_withME : strOK (withME s s.mats ex₁) = strOK (withME s s.mats ex₂) := by
  funext lay R E sh
  unfold strOK
  rw [slotSizeB_withME s ex₁ ex₂, unitSlotB_withME s ex₁ ex₂]

/-- `entOK` does not depend on the extra identities of the shape. -/
theorem entOK_withME : entOK (withME s s.mats ex₁) = entOK (withME s s.mats ex₂) := by
  funext lay R E
  unfold entOK
  rw [rolesOK_withME' s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂, strOK_withME s ex₁ ex₂]

/-- `strIds` does not depend on the extra identities of the shape. -/
theorem strIds_withME : strIds (withME s s.mats ex₁) = strIds (withME s s.mats ex₂) := by
  funext lay R sh S
  unfold strIds
  rw [uq_withME' s ex₁ ex₂]

/-- `entIds` does not depend on the extra identities of the shape. -/
theorem entIds_withME : entIds (withME s s.mats ex₁) = entIds (withME s s.mats ex₂) := by
  funext lay R E t n cE
  unfold entIds
  rw [uq_withME' s ex₁ ex₂, strIds_withME s ex₁ ex₂]

/-! ### The coupons -/

/-- `vacOK` does not depend on the extra identities of the shape. -/
theorem vacOK_withME : vacOK (withME s s.mats ex₁) = vacOK (withME s s.mats ex₂) := by
  funext R v
  unfold vacOK
  rw [slotSizeB_withME s ex₁ ex₂]

/-- `nfOK` does not depend on the extra identities of the shape. -/
theorem nfOK_withME : nfOK (withME s s.mats ex₁) = nfOK (withME s s.mats ex₂) := by
  funext R cp
  unfold nfOK
  rw [slotSizeB_withME s ex₁ ex₂, unitSlotB_withME s ex₁ ex₂, vacOK_withME s ex₁ ex₂]

/-- `jnOK` does not depend on the extra identities of the shape. -/
theorem jnOK_withME : jnOK (withME s s.mats ex₁) = jnOK (withME s s.mats ex₂) := by
  funext lay R E C sh j
  unfold jnOK
  rw [nfOK_withME s ex₁ ex₂]

/-- `vnOK` does not depend on the extra identities of the shape. -/
theorem vnOK_withME : vnOK (withME s s.mats ex₁) = vnOK (withME s s.mats ex₂) := by
  funext lay R E C sh n
  unfold vnOK
  rw [unitSlotB_withME s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂, nfOK_withME s ex₁ ex₂]

/-- `cpnOK` does not depend on the extra identities of the shape. -/
theorem cpnOK_withME : cpnOK (withME s s.mats ex₁) = cpnOK (withME s s.mats ex₂) := by
  funext lay R E C d
  unfold cpnOK
  rw [entOK_withME s ex₁ ex₂, jnOK_withME s ex₁ ex₂, vnOK_withME s ex₁ ex₂, nfOK_withME s ex₁ ex₂]

/-- `nfIds` does not depend on the extra identities of the shape. -/
theorem nfIds_withME : nfIds (withME s s.mats ex₁) = nfIds (withME s s.mats ex₂) := by
  funext lay R cp
  unfold nfIds
  rw [uq_withME' s ex₁ ex₂]

/-- `jnIdsAt` does not depend on the extra identities of the shape. -/
theorem jnIdsAt_withME : jnIdsAt (withME s s.mats ex₁) = jnIdsAt (withME s s.mats ex₂) := by
  funext lay R E C sh j
  unfold jnIdsAt
  rw [uq_withME' s ex₁ ex₂]

/-- `vnIdsAt` does not depend on the extra identities of the shape. -/
theorem vnIdsAt_withME : vnIdsAt (withME s s.mats ex₁) = vnIdsAt (withME s s.mats ex₂) := by
  funext lay R E C d sh n
  unfold vnIdsAt
  rw [uq_withME' s ex₁ ex₂]

/-- `cpnIds` does not depend on the extra identities of the shape. -/
theorem cpnIds_withME : cpnIds (withME s s.mats ex₁) = cpnIds (withME s s.mats ex₂) := by
  funext lay R E C d
  unfold cpnIds
  rw [jnIdsAt_withME s ex₁ ex₂, vnIdsAt_withME s ex₁ ex₂, nfIds_withME s ex₁ ex₂]

/-! ### The dual cubes and the source-1 cubes -/

/-- `baseOK` does not depend on the extra identities of the shape. -/
theorem baseOK_withME : baseOK (withME s s.mats ex₁) = baseOK (withME s s.mats ex₂) := by
  funext lay R
  unfold baseOK
  rw [rolesOK_withME' s ex₁ ex₂]

/-- `dualCubeIds` does not depend on the extra identities of the shape. -/
theorem dualCubeIds_withME : dualCubeIds (withME s s.mats ex₁) = dualCubeIds (withME s s.mats ex₂) := by
  funext lay R
  unfold dualCubeIds
  rw [uq_withME' s ex₁ ex₂, uqq_withME' s ex₁ ex₂]

/-- `oneCubeIds` does not depend on the extra identities of the shape. -/
theorem oneCubeIds_withME : oneCubeIds (withME s s.mats ex₁) = oneCubeIds (withME s s.mats ex₂) := by
  funext lay R
  unfold oneCubeIds
  rw [uq_withME' s ex₁ ex₂, uqq_withME' s ex₁ ex₂]

/-! ### The banks -/

/-- `curOK` does not depend on the extra identities of the shape. -/
theorem curOK_withME : curOK (withME s s.mats ex₁) = curOK (withME s s.mats ex₂) := by
  funext R B m
  unfold curOK
  rw [slotSizeB_withME s ex₁ ex₂]

/-- `bankOK` does not depend on the extra identities of the shape. -/
theorem bankOK_withME : bankOK (withME s s.mats ex₁) = bankOK (withME s s.mats ex₂) := by
  funext lay R B
  unfold bankOK
  rw [rolesOK_withME' s ex₁ ex₂, curOK_withME s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂]

/-- `nat2Ids` does not depend on the extra identities of the shape. -/
theorem nat2Ids_withME : nat2Ids (withME s s.mats ex₁) = nat2Ids (withME s s.mats ex₂) := by
  funext lay R Y X J
  unfold nat2Ids
  rw [uq_withME' s ex₁ ex₂]

/-- `curIds` does not depend on the extra identities of the shape. -/
theorem curIds_withME : curIds (withME s s.mats ex₁) = curIds (withME s s.mats ex₂) := by
  funext lay R B m
  unfold curIds
  rw [uq_withME' s ex₁ ex₂]

/-- `prodIds` does not depend on the extra identities of the shape. -/
theorem prodIds_withME : prodIds (withME s s.mats ex₁) = prodIds (withME s s.mats ex₂) := by
  funext lay R B p
  unfold prodIds
  rw [nat2Ids_withME s ex₁ ex₂]

/-- `transIdsB` does not depend on the extra identities of the shape. -/
theorem transIdsB_withME : transIdsB (withME s s.mats ex₁) = transIdsB (withME s s.mats ex₂) := by
  funext lay R B t
  unfold transIdsB
  rw [nat2Ids_withME s ex₁ ex₂]

/-- `readerIds` does not depend on the extra identities of the shape. -/
theorem readerIds_withME : readerIds (withME s s.mats ex₁) = readerIds (withME s s.mats ex₂) := by
  funext lay R B r
  unfold readerIds
  rw [uq_withME' s ex₁ ex₂]

/-- `bankIds` does not depend on the extra identities of the shape. -/
theorem bankIds_withME : bankIds (withME s s.mats ex₁) = bankIds (withME s s.mats ex₂) := by
  funext lay R B
  unfold bankIds
  rw [curIds_withME s ex₁ ex₂, prodIds_withME s ex₁ ex₂, transIdsB_withME s ex₁ ex₂, readerIds_withME s ex₁ ex₂]

/-! ### The decoders of the unit, `U_i = 0` and the block maps -/

/-- `udecOK` does not depend on the extra identities of the shape. -/
theorem udecOK_withME : udecOK (withME s s.mats ex₁) = udecOK (withME s s.mats ex₂) := by
  funext lay R U
  unfold udecOK
  rw [rolesOK_withME' s ex₁ ex₂]

/-- `udecIds` does not depend on the extra identities of the shape. -/
theorem udecIds_withME : udecIds (withME s s.mats ex₁) = udecIds (withME s s.mats ex₂) := by
  funext lay R U
  unfold udecIds
  rw [uq_withME' s ex₁ ex₂]

/-- `uzeroIds` of the shape with extra identities `ex₁` is `uzeroIds` of the shape. -/
theorem uzeroIds_withME_self (lay : EvenLayout) : uzeroIds (withME s s.mats ex₁) lay = uzeroIds s lay := rfl

/-- `uzeroIds` does not depend on the extra identities of the shape. -/
theorem uzeroIds_withME (lay : EvenLayout) :
    uzeroIds (withME s s.mats ex₁) lay = uzeroIds (withME s s.mats ex₂) lay :=
  (uzeroIds_withME_self s ex₁ lay).trans (uzeroIds_withME_self s ex₂ lay).symm

/-- `blocksGenB` does not depend on the extra identities of the shape. -/
theorem blocksGenB_withME : blocksGenB (withME s s.mats ex₁) = blocksGenB (withME s s.mats ex₂) := by
  unfold blocksGenB
  rw [nrem_withME s ex₁ ex₂, eblk_withME s ex₁ ex₂, catGens_withME s ex₁ ex₂]

/-! ### The pieces and the old generators -/

/-- `tagUnits` does not depend on the extra identities of the shape. -/
theorem tagUnits_withME : tagUnits (withME s s.mats ex₁) = tagUnits (withME s s.mats ex₂) := by
  funext lay R t
  unfold tagUnits
  rw [unitSlotB_withME s ex₁ ex₂]

/-- `pcOK` does not depend on the extra identities of the shape. -/
theorem pcOK_withME : pcOK (withME s s.mats ex₁) = pcOK (withME s s.mats ex₂) := by
  funext lay R Q
  unfold pcOK
  rw [rolesOK_withME' s ex₁ ex₂, nrem_withME s ex₁ ex₂, dim_withME s ex₁ ex₂, tagUnits_withME s ex₁ ex₂,
    slotSizeB_withME s ex₁ ex₂]

/-- `pcTensorIds` does not depend on the extra identities of the shape. -/
theorem pcTensorIds_withME : pcTensorIds (withME s s.mats ex₁) = pcTensorIds (withME s s.mats ex₂) := by
  funext lay R T t
  unfold pcTensorIds
  rw [uq_withME' s ex₁ ex₂, uqq_withME' s ex₁ ex₂]

/-- `pcIds` does not depend on the extra identities of the shape. -/
theorem pcIds_withME : pcIds (withME s s.mats ex₁) = pcIds (withME s s.mats ex₂) := by
  funext lay R Q
  unfold pcIds
  rw [pcTensorIds_withME s ex₁ ex₂]

/-- `ogOK` does not depend on the extra identities of the shape. -/
theorem ogOK_withME : ogOK (withME s s.mats ex₁) = ogOK (withME s s.mats ex₂) := by
  funext R Q B C G
  unfold ogOK
  rw [catGens_withME s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂, unitSlotB_withME s ex₁ ex₂]

/-! ### The completions -/

/-- `stepEntry` does not depend on the extra identities of the shape. -/
theorem stepEntry_withME : stepEntry (withME s s.mats ex₁) = stepEntry (withME s s.mats ex₂) := by
  funext Q c p
  unfold stepEntry
  rw [eblk_withME s ex₁ ex₂]

/-- `pathStepB` does not depend on the extra identities of the shape. -/
theorem pathStepB_withME : pathStepB (withME s s.mats ex₁) = pathStepB (withME s s.mats ex₂) := by
  funext R Q st p
  unfold pathStepB
  rw [stepEntry_withME s ex₁ ex₂, eblk_withME s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂, dimC_withME s ex₁ ex₂]

/-- `pathOK` does not depend on the extra identities of the shape. -/
theorem pathOK_withME : pathOK (withME s s.mats ex₁) = pathOK (withME s s.mats ex₂) := by
  funext R Q path
  unfold pathOK
  rw [pathStepB_withME s ex₁ ex₂]

/-- `vStep` does not depend on the extra identities of the shape. -/
theorem vStep_withME : vStep (withME s s.mats ex₁) = vStep (withME s s.mats ex₂) := by
  funext R Q st p
  unfold vStep
  rw [stepEntry_withME s ex₁ ex₂]

/-- `vState` does not depend on the extra identities of the shape. -/
theorem vState_withME : vState (withME s s.mats ex₁) = vState (withME s s.mats ex₂) := by
  funext R Q path
  unfold vState
  rw [vStep_withME s ex₁ ex₂]

/-- `genEntry` does not depend on the extra identities of the shape. -/
theorem genEntry_withME : genEntry (withME s s.mats ex₁) = genEntry (withME s s.mats ex₂) := by
  funext Q g
  unfold genEntry
  rw [eblk_withME s ex₁ ex₂]

/-- `genIn` does not depend on the extra identities of the shape. -/
theorem genIn_withME : genIn (withME s s.mats ex₁) = genIn (withME s s.mats ex₂) := by
  funext Q Nr g
  unfold genIn
  rw [genEntry_withME s ex₁ ex₂]

/-- `gammaToks` does not depend on the extra identities of the shape. -/
theorem gammaToks_withME : gammaToks (withME s s.mats ex₁) = gammaToks (withME s s.mats ex₂) := by
  funext R Q Nr g
  unfold gammaToks
  rw [vState_withME s ex₁ ex₂, genEntry_withME s ex₁ ex₂]

/-- `gammaIds` does not depend on the extra identities of the shape. -/
theorem gammaIds_withME : gammaIds (withME s s.mats ex₁) = gammaIds (withME s s.mats ex₂) := by
  funext R Q Nr g
  unfold gammaIds
  rw [genIn_withME s ex₁ ex₂, gammaToks_withME s ex₁ ex₂]

/-- `unitsB` does not depend on the extra identities of the shape. -/
theorem unitsB_withME : unitsB (withME s s.mats ex₁) = unitsB (withME s s.mats ex₂) := by
  funext R n
  unfold unitsB
  rw [unitSlotB_withME s ex₁ ex₂]

/-- `complOK` does not depend on the extra identities of the shape. -/
theorem complOK_withME : complOK (withME s s.mats ex₁) = complOK (withME s s.mats ex₂) := by
  funext R Q lay B Nr
  unfold complOK
  rw [rolesOK_withME' s ex₁ ex₂, pathOK_withME s ex₁ ex₂, vState_withME s ex₁ ex₂, eblk_withME s ex₁ ex₂,
    genEntry_withME s ex₁ ex₂, slotSizeB_withME s ex₁ ex₂, dimC_withME s ex₁ ex₂, genIn_withME s ex₁ ex₂,
    nfOK_withME s ex₁ ex₂, unitsB_withME s ex₁ ex₂, catGens_withME s ex₁ ex₂]

/-- `complIds` does not depend on the extra identities of the shape. -/
theorem complIds_withME : complIds (withME s s.mats ex₁) = complIds (withME s s.mats ex₂) := by
  funext R Q lay Nr
  unfold complIds
  rw [vState_withME s ex₁ ex₂, dimC_withME s ex₁ ex₂, gammaIds_withME s ex₁ ex₂, nfIds_withME s ex₁ ex₂]

end Headers

section Components

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {lay : EvenLayout} {hs ex : List (List MTok × List MTok)}

/-- With at least 2 header identities, appending further identities does not change `rolesOf`. -/
theorem rolesOf_withME (hn : 2 ≤ hs.length) : rolesOf (withME s s.mats (hs ++ ex)) = rolesOf (withME s s.mats hs) := by
  unfold rolesOf; rw [header2_withME s hn ex]

/-- With at least 3 header identities, appending further identities does not change `entRolesOf`. -/
theorem entRolesOf_withME (hn : 3 ≤ hs.length) :
    entRolesOf (withME s s.mats (hs ++ ex)) = entRolesOf (withME s s.mats hs) := by
  unfold entRolesOf; rw [header3_withME s hn ex]

/-- With at least 4 header identities, appending further identities does not change `cpnRolesOf`. -/
theorem cpnRolesOf_withME (hn : 4 ≤ hs.length) :
    cpnRolesOf (withME s s.mats (hs ++ ex)) = cpnRolesOf (withME s s.mats hs) := by
  unfold cpnRolesOf; rw [header4_withME s hn ex]

/-- With at least 5 header identities, appending further identities does not change `bankRolesOf`. -/
theorem bankRolesOf_withME (hn : 5 ≤ hs.length) :
    bankRolesOf (withME s s.mats (hs ++ ex)) = bankRolesOf (withME s s.mats hs) := by
  unfold bankRolesOf; rw [header5_withME s hn ex]

/-- With at least 6 header identities, appending further identities does not change `udecRolesOf`. -/
theorem udecRolesOf_withME (hn : 6 ≤ hs.length) :
    udecRolesOf (withME s s.mats (hs ++ ex)) = udecRolesOf (withME s s.mats hs) := by
  unfold udecRolesOf; rw [header6_withME s hn ex]

/-- With at least 7 header identities, appending further identities does not change `pRolesOf`. -/
theorem pRolesOf_withME (hn : 7 ≤ hs.length) :
    pRolesOf (withME s s.mats (hs ++ ex)) = pRolesOf (withME s s.mats hs) := by
  unfold pRolesOf; rw [header7_withME s hn ex]

/-- With at least 8 header identities, appending further identities does not change `gRolesOf`. -/
theorem gRolesOf_withME (hn : 8 ≤ hs.length) :
    gRolesOf (withME s s.mats (hs ++ ex)) = gRolesOf (withME s s.mats hs) := by
  unfold gRolesOf; rw [header8_withME s hn ex]

/-- With at least 9 header identities, appending further identities does not change `nRolesOf`. -/
theorem nRolesOf_withME (hn : 9 ≤ hs.length) :
    nRolesOf (withME s s.mats (hs ++ ex)) = nRolesOf (withME s s.mats hs) := by
  unfold nRolesOf; rw [header9_withME s hn ex]

/-- With at least 3 header identities, appending further identities does not change `entOf`. -/
theorem entOf_withME (hn : 3 ≤ hs.length) :
    entOf c cc (withME s s.mats (hs ++ ex)) lay = entOf c cc (withME s s.mats hs) lay := by
  unfold entOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), entRolesOf_withME hn, entOK_withME s (hs ++ ex) hs,
    entIds_withME s (hs ++ ex) hs]

/-- Appending further identities does not change `blockGenOf`. -/
theorem blockGenOf_withME :
    blockGenOf c cc (withME s s.mats (hs ++ ex)) lay = blockGenOf c cc (withME s s.mats hs) lay := by
  unfold blockGenOf
  rw [blocksGenB_withME s (hs ++ ex) hs]

/-- With at least 4 header identities, appending further identities does not change `cpnOf`. -/
theorem cpnOf_withME (hn : 4 ≤ hs.length) :
    cpnOf c cc (withME s s.mats (hs ++ ex)) lay = cpnOf c cc (withME s s.mats hs) lay := by
  unfold cpnOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), entRolesOf_withME (by omega : 3 ≤ hs.length),
    cpnRolesOf_withME hn, cpnOK_withME s (hs ++ ex) hs, cpnIds_withME s (hs ++ ex) hs]

/-- With at least 2 header identities, appending further identities does not change `baseOf`. -/
theorem baseOf_withME (hn : 2 ≤ hs.length) :
    baseOf c cc (withME s s.mats (hs ++ ex)) lay = baseOf c cc (withME s s.mats hs) lay := by
  unfold baseOf
  rw [rolesOf_withME hn, baseOK_withME s (hs ++ ex) hs, dualCubeIds_withME s (hs ++ ex) hs,
    oneCubeIds_withME s (hs ++ ex) hs]

/-- With at least 5 header identities, appending further identities does not change `bankOf`. -/
theorem bankOf_withME (hn : 5 ≤ hs.length) :
    bankOf c cc (withME s s.mats (hs ++ ex)) lay = bankOf c cc (withME s s.mats hs) lay := by
  unfold bankOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), cpnRolesOf_withME (by omega : 4 ≤ hs.length),
    bankRolesOf_withME hn, bankOK_withME s (hs ++ ex) hs, bankIds_withME s (hs ++ ex) hs]

/-- With at least 6 header identities, appending further identities does not change `udecOf`. -/
theorem udecOf_withME (hn : 6 ≤ hs.length) :
    udecOf c cc (withME s s.mats (hs ++ ex)) lay = udecOf c cc (withME s s.mats hs) lay := by
  unfold udecOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), udecRolesOf_withME hn, udecOK_withME s (hs ++ ex) hs,
    udecIds_withME s (hs ++ ex) hs]

/-- Appending further identities does not change `uzeroOf`. -/
theorem uzeroOf_withME : uzeroOf c cc (withME s s.mats (hs ++ ex)) lay = uzeroOf c cc (withME s s.mats hs) lay :=
  uzeroIds_withME s (hs ++ ex) hs lay

/-- With at least 7 header identities, appending further identities does not change `pcOf`. -/
theorem pcOf_withME (hn : 7 ≤ hs.length) :
    pcOf c cc (withME s s.mats (hs ++ ex)) lay = pcOf c cc (withME s s.mats hs) lay := by
  unfold pcOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), pRolesOf_withME hn, pcOK_withME s (hs ++ ex) hs,
    pcIds_withME s (hs ++ ex) hs]

/-- With at least 8 header identities, appending further identities does not change `ogOf`. -/
theorem ogOf_withME (hn : 8 ≤ hs.length) :
    ogOf c cc (withME s s.mats (hs ++ ex)) lay = ogOf c cc (withME s s.mats hs) lay := by
  unfold ogOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), pRolesOf_withME (by omega : 7 ≤ hs.length),
    bankRolesOf_withME (by omega : 5 ≤ hs.length), cpnRolesOf_withME (by omega : 4 ≤ hs.length),
    gRolesOf_withME hn, ogOK_withME s (hs ++ ex) hs]

/-- With at least 9 header identities, appending further identities does not change `complOf`. -/
theorem complOf_withME (hn : 9 ≤ hs.length) :
    complOf c cc (withME s s.mats (hs ++ ex)) lay = complOf c cc (withME s s.mats hs) lay := by
  unfold complOf
  rw [rolesOf_withME (by omega : 2 ≤ hs.length), pRolesOf_withME (by omega : 7 ≤ hs.length),
    bankRolesOf_withME (by omega : 5 ≤ hs.length), nRolesOf_withME hn, complOK_withME s (hs ++ ex) hs,
    complIds_withME s (hs ++ ex) hs]

end Components

/-- **The further identities of an even certificate read a shape only through its headers** (`moreQ`, at nine or
more headers: the layout, the roles, the entrance roles, the coupon roles, the bank roles, the decoders of the
unit, the piece roles, the cup roles and the name roles). -/
theorem headersOnly_moreQ {n : ℕ} (hn : 9 ≤ n) : HeadersOnly n moreQ := by
  intro c cc s lay hs ex hl
  have h1 := headersOnly_moreOf (n := n) (by omega) c cc s lay hs ex hl
  unfold moreQ moreG moreP moreV moreU moreT moreC moreE
  rw [h1, entOf_withME (by omega), blockGenOf_withME, cpnOf_withME (by omega), baseOf_withME (by omega),
    bankOf_withME (by omega), udecOf_withME (by omega), uzeroOf_withME, pcOf_withME (by omega),
    ogOf_withME (by omega), complOf_withME (by omega)]

end SymPlGH.Decision.Even.Exist
