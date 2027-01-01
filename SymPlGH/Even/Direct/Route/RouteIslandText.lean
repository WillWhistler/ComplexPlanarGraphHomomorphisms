module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCoupons

/-!
# The island cores of the compressed expression of a state

Lemma 14.37 (the island cores, ending at the root of the tree), Lemma 14.34 (the cuts), read at a respelled state (the
respelling gives every occurrence of a word its own address).

Every composite passing the island test in the compressed expression of a state lies in the expression of an owner
with the plain caps (`island_compress`, `island_withReads`, `island_translateRecipeCut`), so it is the translation of
an island of the recipe of the owner (`islandsR_translate`). When every island of every owner recipe translates to an
island core with independent leg addresses whose decoders read their legs on summed letters, the compressed expression
has its island cores of that form (`coresC_compressReplayC`). At a respelled state the islands of the owners are
respellings of island cores, which translate to such island cores when the admitted decoders of the respelling compile
to decoders with summed legs (`coresC_core_of_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Text

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]
  (closeL localL stripL leafL : ℕ → Bool) (sm : Fin n → Bool) (lo : Letter → Fin n)

variable {decOK : ℕ → ℕ → ℕ → Prop} {ws₀ ws₁ : WordProgram}

end Text

/-! ## The core tables of a compressed expression -/

section CoreTables

variable {n : ℕ} {S : CouponSignature n} (coreL : ℕ → Bool) (island : CExpr S → Bool)

/-- **The tables of core labels lie inside the island cores** (Lemma 14.37): every table of a label passing the
core test, outside the composites passing the island test, is excluded. -/
def CExpr.CoreTablesIn : CExpr S → Prop
  | .comp f g => island (.comp f g) = true ∨ (CExpr.CoreTablesIn f ∧ CExpr.CoreTablesIn g)
  | .tensor f g => CExpr.CoreTablesIn f ∧ CExpr.CoreTablesIn g
  | .table l _ _ => coreL l = false
  | _ => True

variable {coreL island}

/-- Core tables in a composite that is not an island are in its left factor. -/
theorem CExpr.CoreTablesIn.comp_left {f g : CExpr S} (h : CExpr.CoreTablesIn coreL island (.comp f g))
    (hi : island (.comp f g) = false) : CExpr.CoreTablesIn coreL island f := by
  rcases h with h | h
  · rw [hi] at h
    cases h
  · exact h.1

/-- Core tables in a composite that is not an island are in its right factor. -/
theorem CExpr.CoreTablesIn.comp_right {f g : CExpr S} (h : CExpr.CoreTablesIn coreL island (.comp f g))
    (hi : island (.comp f g) = false) : CExpr.CoreTablesIn coreL island g := by
  rcases h with h | h
  · rw [hi] at h
    cases h
  · exact h.2

/-- Core tables in a tensor are in its left factor. -/
theorem CExpr.CoreTablesIn.tensor_left {f g : CExpr S} (h : CExpr.CoreTablesIn coreL island (.tensor f g)) :
    CExpr.CoreTablesIn coreL island f :=
  h.1

/-- Core tables in a tensor are in its right factor. -/
theorem CExpr.CoreTablesIn.tensor_right {f g : CExpr S} (h : CExpr.CoreTablesIn coreL island (.tensor f g)) :
    CExpr.CoreTablesIn coreL island g :=
  h.2

/-- **A table leaf outside the island cores has no core label.** -/
theorem CExpr.CoreTablesIn.table {l : ℕ} {s t : ℕ × Bool} (h : CExpr.CoreTablesIn coreL island (.table l s t)) :
    coreL l = false :=
  h

/-- An expression without tables has its core tables inside the island cores. -/
theorem coreTablesIn_of_tableFree : ∀ {c : CExpr S}, CTableFree c → CExpr.CoreTablesIn coreL island c
  | .comp _ _, h => Or.inr ⟨coreTablesIn_of_tableFree h.1, coreTablesIn_of_tableFree h.2⟩
  | .tensor _ _, h => ⟨coreTablesIn_of_tableFree h.1, coreTablesIn_of_tableFree h.2⟩
  | .table _ _ _, h => h.elim
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- Rotating keeps the core tables. -/
theorem coreTablesIn_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : CExpr.CoreTablesIn coreL island c) : CExpr.CoreTablesIn coreL island (rotNode e0 addr p row c) := by
  unfold rotNode rotateExpr
  exact Or.inr ⟨Or.inr ⟨coreTablesIn_of_tableFree trivial, ⟨coreTablesIn_of_tableFree trivial, hc⟩,
    coreTablesIn_of_tableFree trivial⟩, coreTablesIn_of_tableFree ⟨⟨trivial, cTableFree_idRow e0 addr row⟩, trivial⟩⟩

/-- Iterated rotation keeps the core tables. -/
theorem coreTablesIn_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), CExpr.CoreTablesIn coreL island x.2 →
      CExpr.CoreTablesIn coreL island (rotK e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h => coreTablesIn_rotK e0 addr k _ (coreTablesIn_rotNode e0 addr p row h)

/-- Capping keeps the core tables. -/
theorem coreTablesIn_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : CExpr.CoreTablesIn coreL island c) : CExpr.CoreTablesIn coreL island (capNode e0 addr p' row c) :=
  Or.inr ⟨hc, coreTablesIn_of_tableFree ⟨trivial, cTableFree_idRow e0 addr row⟩⟩

/-- Fusion keeps the core tables. -/
theorem coreTablesIn_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × CExpr S}
    (hx : CExpr.CoreTablesIn coreL island x.2) (hy : CExpr.CoreTablesIn coreL island y.2) :
    CExpr.CoreTablesIn coreL island (fuseNodes e0 addr e b x y).2 := by
  unfold fuseNodes
  exact coreTablesIn_capNode e0 addr _ _ (coreTablesIn_rotK e0 addr _ _
    ⟨coreTablesIn_rotK e0 addr _ _ hx, coreTablesIn_rotK e0 addr _ _ hy⟩)

/-- Capping a loop keeps the core tables. -/
theorem coreTablesIn_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × CExpr S}
    (hx : CExpr.CoreTablesIn coreL island x.2) : CExpr.CoreTablesIn coreL island (capLoop e0 addr e b x).2 := by
  unfold capLoop
  exact coreTablesIn_capNode e0 addr _ _ (coreTablesIn_rotK e0 addr _ _ hx)

/-- An elimination step keeps the core tables. -/
theorem coreTablesIn_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {L : List (List (ℕ × Bool) × CExpr S)}
    (hL : ∀ z ∈ L, CExpr.CoreTablesIn coreL island z.2) :
    ∀ z ∈ elimStep e0 addr L, CExpr.CoreTablesIn coreL island z.2 := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    have perm := (fuseSplit_spec hs).1
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact coreTablesIn_fuseNodes e0 addr _ _ (hL x (perm.symm.subset List.mem_cons_self))
        (hL y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      have perm := (capSplit_spec hs).1
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact coreTablesIn_capLoop e0 addr _ _ (hL x (perm.symm.subset List.mem_cons_self))
      · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact hL

/-- Elimination keeps the core tables. -/
theorem coreTablesIn_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (L : List (List (ℕ × Bool) × CExpr S)), (∀ z ∈ L, CExpr.CoreTablesIn coreL island z.2) →
      ∀ z ∈ eliminate e0 addr k L, CExpr.CoreTablesIn coreL island z.2
  | 0, _, hL => hL
  | k + 1, _, hL => coreTablesIn_eliminate e0 addr k _ (coreTablesIn_elimStep e0 addr hL)

/-- Closing the nodes keeps the core tables. -/
theorem coreTablesIn_closeNodes (e0 : ℕ) :
    ∀ L : List (List (ℕ × Bool) × CExpr S), (∀ z ∈ L, CExpr.CoreTablesIn coreL island z.2) →
      CExpr.CoreTablesIn coreL island (closeNodes e0 L)
  | [], _ => trivial
  | x :: rest, hL => ⟨hL x List.mem_cons_self,
      coreTablesIn_closeNodes e0 rest fun z hz => hL z (List.mem_cons_of_mem _ hz)⟩

/-- Adding reads keeps the core tables. -/
theorem coreTablesIn_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {c : CExpr S}, CExpr.CoreTablesIn coreL island c →
      CExpr.CoreTablesIn coreL island (withReads letter endOf e0 addr row pieces c)
  | [], _, h => h
  | st :: rest, c, h => by
      unfold withReads
      rw [List.foldl_cons]
      by_cases hp : readPort endOf st ∈ row
      · rw [ite_eq_left hp]
        exact coreTablesIn_withReads letter endOf e0 addr row rest
          (Or.inr ⟨h, coreTablesIn_of_tableFree (cTableFree_readLayer e0 addr _ (cTableFree_readPiece _ _) row)⟩)
      · rw [ite_eq_right hp]
        exact coreTablesIn_withReads letter endOf e0 addr row rest h

end CoreTables

/-! ## The core tables of the compressed expression of a state -/

section CoreText

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K] {coreL closeL : ℕ → Bool}
  (NT : NodeTables S) (ws : WordProgram)

/-- A table of list `1` with the readers of its fresh outputs has its core tables inside the island cores when its
label is no core label. -/
theorem coreTablesIn_tableExpr {l s t : ℕ} (hl : coreL l = false) :
    CExpr.CoreTablesIn coreL (isIslandC closeL) (tableExpr NT ws l s t) := by
  unfold tableExpr
  split
  · rename_i r hr
    refine Or.inr ⟨hl, coreTablesIn_of_tableFree ?_⟩
    unfold freshReadOf at hr
    split_ifs at hr
    exact cTableFree_tensorList _ (cTableFree_zipWith_freshPiece _ _ _ _) hr
  · exact hl

/-- **A coupon expression of a label off the core has its core tables inside the island cores**: its tables are of
its own label. -/
theorem coreTablesIn_couponExpr {l s t : ℕ} (hl : coreL l = false) :
    CExpr.CoreTablesIn coreL (isIslandC closeL) (couponExpr NT ws l s t) := by
  unfold couponExpr
  split_ifs
  · split
    · rename_i r hr
      exact Or.inr ⟨coreTablesIn_of_tableFree (cTableFree_inReadOf hr), coreTablesIn_tableExpr NT ws hl⟩
    · exact coreTablesIn_tableExpr NT ws hl
  · split
    · split
      · exact coreTablesIn_of_tableFree ⟨trivial, trivial, trivial, trivial⟩
      · exact coreTablesIn_of_tableFree ⟨trivial, trivial, trivial⟩
    · trivial

end CoreText

end SymPlGH.Record.Direct
