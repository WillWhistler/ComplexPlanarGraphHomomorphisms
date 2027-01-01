module

public import SymPlGH.Even.Direct.Route.RouteIslandCore

/-!
# The island cores of the route with the readers at the cuts

For Lemma 14.34 (a circle has its start at a cut, read directly on the indicated letter) and Lemma 14.37 (the island
cores).

The compressed expression of a state with the readers at the cuts of its circles (`routeCC`) has the island cores of
the compressed expression without them (`routeC`):
* a compiled cap of a cut is a read layer followed by a cap, with no table (`cTableFree_cutCap`), and so are the read
  layers of the strand starts (`cTableFree_readLayer`);
* the readers of the strand starts compose a node expression with read layers (`island_withReads`), and the moves of the
  elimination compose node expressions with cups, caps and identities (`island_elimStep`); so every island core of the
  compressed expression is one of a node expression when no node expression is a bare table (`island_compress`), and
  every node expression occurs in it (`occurs_compress`);
* the expression of an owner with the compiled caps has the island cores of its expression with the plain caps when no
  cut falls on a cap word inside an island core (`IslandCapsUncut`, `island_translateRecipeCut`), its coupons being read
  on the words of the drawing, which keep their nodes in the program with the cuts (`couponExpr_append`).
The tables of an island core are read at addresses of the program of the drawing, so the words of its leaves are the
same in the two programs (`routeCC_island_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)

variable {n : ℕ} {S : CouponSignature n}

/-! ## Subterms -/

/-- **A subterm of a compressed expression**, at any place. -/
inductive COccurs (J : CExpr S) : CExpr S → Prop
  | refl : COccurs J J
  | compL {f g : CExpr S} : COccurs J f → COccurs J (.comp f g)
  | compR {f g : CExpr S} : COccurs J g → COccurs J (.comp f g)
  | tens_l {f g : CExpr S} : COccurs J f → COccurs J (.tensor f g)
  | tens_r {f g : CExpr S} : COccurs J g → COccurs J (.tensor f g)

/-- Occurrence of subexpressions is transitive. -/
theorem COccurs.trans {J K c : CExpr S} (h₁ : COccurs J K) (h₂ : COccurs K c) : COccurs J c := by
  induction h₂ with
  | refl => exact h₁
  | compL _ ih => exact .compL ih
  | compR _ ih => exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | tens_r _ ih => exact .tens_r ih

/-- A subexpression of a composite is the composite or a subexpression of a factor. -/
theorem COccurs.comp_inv {J f g : CExpr S} (h : COccurs J (.comp f g)) :
    J = .comp f g ∨ COccurs J f ∨ COccurs J g := by
  cases h with
  | refl => exact Or.inl rfl
  | compL h => exact Or.inr (Or.inl h)
  | compR h => exact Or.inr (Or.inr h)

/-- A subexpression of a tensor is the tensor or a subexpression of a factor. -/
theorem COccurs.tensor_inv {J f g : CExpr S} (h : COccurs J (.tensor f g)) :
    J = .tensor f g ∨ COccurs J f ∨ COccurs J g := by
  cases h with
  | refl => exact Or.inl rfl
  | tens_l h => exact Or.inr (Or.inl h)
  | tens_r h => exact Or.inr (Or.inr h)

/-- A subterm at its place is a subterm. -/
theorem cOccurs_of_subAt {c : CExpr S} {q v : ℕ} {J : CExpr S} {q' v' : ℕ} (h : SubAt c q v J q' v') :
    COccurs J c := by
  induction h with
  | refl => exact .refl
  | compL _ ih => exact (COccurs.compL .refl).trans ih
  | compR _ ih => exact (COccurs.compR .refl).trans ih
  | tens_l _ ih => exact (COccurs.tens_l .refl).trans ih
  | tens_r _ ih => exact (COccurs.tens_r .refl).trans ih

/-! ## Island cores and tables -/

/-- **A compressed expression without tables.** -/
def CTableFree : CExpr S → Prop
  | .table _ _ _ => False
  | .comp f g => CTableFree f ∧ CTableFree g
  | .tensor f g => CTableFree f ∧ CTableFree g
  | _ => True

/-- An expression that is not a bare table. -/
def CNotTable (c : CExpr S) : Prop := ∀ l s t, c ≠ .table l s t

/-- An island is a closing table composed with an expression. -/
theorem isIslandC_eq_true {closeL : ℕ → Bool} {J : CExpr S} (h : isIslandC closeL J = true) :
    ∃ l s t U, J = .comp (.table l s t) U ∧ closeL l = true := by
  match J, h with
  | .comp (.table l s t) U, h => exact ⟨l, s, t, U, rfl, h⟩

/-- **An expression without tables has no island core.** -/
theorem not_island_of_tableFree {closeL : ℕ → Bool} {J c : CExpr S} (h : COccurs J c) (hc : CTableFree c) :
    isIslandC closeL J = false := by
  induction h with
  | refl =>
      rcases hJ : isIslandC closeL J with _ | _
      · rfl
      · obtain ⟨l, s, t, U, rfl, -⟩ := isIslandC_eq_true hJ
        exact hc.1.elim
  | compL _ ih => exact ih hc.1
  | compR _ ih => exact ih hc.2
  | tens_l _ ih => exact ih hc.1
  | tens_r _ ih => exact ih hc.2

/-- An island core does not lie in an expression without tables. -/
theorem false_of_island_tableFree {closeL : ℕ → Bool} {J c : CExpr S} (h : COccurs J c) (hc : CTableFree c)
    (hJ : isIslandC closeL J = true) : False := by
  rw [not_island_of_tableFree h hc] at hJ
  exact Bool.false_ne_true hJ

/-- An island core composed after an expression that is not a bare table lies in one of the two arms. -/
theorem island_comp {closeL : ℕ → Bool} {J f g : CExpr S} (hf : CNotTable f) (h : COccurs J (.comp f g))
    (hJ : isIslandC closeL J = true) : COccurs J f ∨ COccurs J g := by
  rcases h.comp_inv with rfl | h | h
  · obtain ⟨l, s, t, U, e, -⟩ := isIslandC_eq_true hJ
    cases e
    exact (hf l s t rfl).elim
  · exact Or.inl h
  · exact Or.inr h

/-- An island inside a tensor lies inside one of its factors. -/
theorem island_tensor {closeL : ℕ → Bool} {J f g : CExpr S} (h : COccurs J (.tensor f g))
    (hJ : isIslandC closeL J = true) : COccurs J f ∨ COccurs J g := by
  rcases h.tensor_inv with rfl | h | h
  · obtain ⟨l, s, t, U, e, -⟩ := isIslandC_eq_true hJ
    cases e
  · exact Or.inl h
  · exact Or.inr h

/-! ## The readers of the strand starts and the compiled caps -/

/-- A read piece has no tables. -/
theorem cTableFree_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    CTableFree (readPiece (S := S) a u) := by
  simp [readPiece, CTableFree]

/-- A read layer over a table-free piece has no tables. -/
theorem cTableFree_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : CTableFree piece) :
    ∀ row : List (ℕ × Bool), CTableFree (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => by
      refine ⟨?_, cTableFree_readLayer e0 addr q0 hp row⟩
      split_ifs
      · exact hp
      · trivial

/-- A cut cap has no tables. -/
theorem cTableFree_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), CTableFree (cutCap (S := S) letter A ts)
  | [] => trivial
  | _ :: ts => ⟨⟨trivial, cTableFree_readPiece _ _⟩, cTableFree_cutCap letter A ts⟩

/-- **The island cores of a node with the readers of its strand starts are those of the node.** -/
theorem island_withReads {closeL : ℕ → Bool} (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), CNotTable c → ∀ J,
      COccurs J (withReads letter endOf e0 addr row pieces c) → isIslandC closeL J = true → COccurs J c
  | [], c, _, J, h, _ => h
  | st :: rest, c, hc, J, h, hJ => by
      unfold withReads at h
      rw [List.foldl_cons] at h
      by_cases hp : readPort endOf st ∈ row
      · rw [ite_eq_left hp] at h
        have hc' : CNotTable (CExpr.comp c (readLayer e0 addr (readPort endOf st)
            (readPieceOf letter endOf st) row)) := fun _ _ _ e => by cases e
        have h' := island_withReads letter endOf e0 addr row rest _ hc' J h hJ
        rcases island_comp hc h' hJ with h'' | h''
        · exact h''
        · exact (false_of_island_tableFree h'' (cTableFree_readLayer e0 addr _ (cTableFree_readPiece _ _) row) hJ).elim
      · rw [ite_eq_right hp] at h
        exact island_withReads letter endOf e0 addr row rest c hc J h hJ

/-! ## The moves of the elimination -/

/-- An identity row has no tables. -/
theorem cTableFree_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool), CTableFree (idRow (S := S) e0 addr row)
  | [] => trivial
  | _ :: row => ⟨trivial, cTableFree_idRow e0 addr row⟩

/-- An island inside a rotated node lies inside the node. -/
theorem island_rotNode {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr S) (J : CExpr S) (h : COccurs J (rotNode e0 addr p row c)) (hJ : isIslandC closeL J = true) :
    COccurs J c := by
  unfold rotNode rotateExpr at h
  have nt : ∀ (w : ℕ × Bool) (x : CExpr S), CNotTable (CExpr.comp (.cup w) x) := fun _ _ _ _ _ e => by cases e
  rcases island_comp (nt _ _) h hJ with h | h
  · rcases island_comp (fun _ _ _ e => by cases e) h hJ with h | h
    · exact (false_of_island_tableFree h trivial hJ).elim
    · rcases island_tensor h hJ with h | h
      · rcases island_tensor h hJ with h | h
        · exact (false_of_island_tableFree h trivial hJ).elim
        · exact h
      · exact (false_of_island_tableFree h trivial hJ).elim
  · exact (false_of_island_tableFree h ⟨⟨trivial, cTableFree_idRow e0 addr row⟩, trivial⟩ hJ).elim

/-- An island inside an iterated rotation lies inside the node. -/
theorem island_rotK {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S) (J : CExpr S), COccurs J (rotK e0 addr k x).2 →
      isIslandC closeL J = true → COccurs J x.2
  | 0, x, J, h, _ => h
  | _ + 1, ([], c), J, h, _ => h
  | k + 1, (p :: row, c), J, h, hJ => by
      have h' := island_rotK e0 addr k _ J h hJ
      exact island_rotNode e0 addr p row c J h' hJ

/-- Iterated rotation keeps a node from being a table. -/
theorem cNotTable_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), CNotTable x.2 → CNotTable (rotK e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), _ => cNotTable_rotK e0 addr k _ fun _ _ _ e => by cases e

/-- An island inside a capped node lies inside the node. -/
theorem island_capNode {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    {c : CExpr S} (hc : CNotTable c) (J : CExpr S) (h : COccurs J (capNode e0 addr p' row c))
    (hJ : isIslandC closeL J = true) : COccurs J c := by
  unfold capNode at h
  rcases island_comp hc h hJ with h | h
  · exact h
  · exact (false_of_island_tableFree h ⟨trivial, cTableFree_idRow e0 addr row⟩ hJ).elim

/-- An island inside a fused node lies inside one of the two nodes. -/
theorem island_fuseNodes {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool)
    (x y : List (ℕ × Bool) × CExpr S) (J : CExpr S) (h : COccurs J (fuseNodes e0 addr e b x y).2)
    (hJ : isIslandC closeL J = true) : COccurs J x.2 ∨ COccurs J y.2 := by
  unfold fuseNodes at h
  have h₁ := island_capNode e0 addr _ _ (cNotTable_rotK e0 addr _ _ fun _ _ _ e => by cases e) J h hJ
  have h₂ := island_rotK e0 addr _ _ J h₁ hJ
  rcases island_tensor h₂ hJ with h₃ | h₃
  · exact Or.inl (island_rotK e0 addr _ _ J h₃ hJ)
  · exact Or.inr (island_rotK e0 addr _ _ J h₃ hJ)

/-- An island inside a capped loop lies inside the node. -/
theorem island_capLoop {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool)
    (x : List (ℕ × Bool) × CExpr S) (hx : CNotTable x.2) (J : CExpr S) (h : COccurs J (capLoop e0 addr e b x).2)
    (hJ : isIslandC closeL J = true) : COccurs J x.2 := by
  unfold capLoop at h
  exact island_rotK e0 addr _ _ J (island_capNode e0 addr _ _ (cNotTable_rotK e0 addr _ _ hx) J h hJ) hJ

/-- The nodes of a list are not bare tables. -/
def NodesNotTable (L : List (List (ℕ × Bool) × CExpr S)) : Prop := ∀ z ∈ L, CNotTable z.2

/-- An elimination step keeps the nodes from being tables. -/
theorem nodesNotTable_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {L : List (List (ℕ × Bool) × CExpr S)}
    (hL : NodesNotTable L) : NodesNotTable (elimStep e0 addr L) := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    have perm := (fuseSplit_spec hs).1
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fun _ _ _ e => by cases e
    · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      have perm := (capSplit_spec hs).1
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact fun _ _ _ e => by cases e
      · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact hL

/-- **The island cores of a step of the elimination are those of its nodes.** -/
theorem island_elimStep {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) {L : List (List (ℕ × Bool) × CExpr S)}
    (hL : NodesNotTable L) (J : CExpr S) (hJ : isIslandC closeL J = true) :
    ∀ z' ∈ elimStep e0 addr L, COccurs J z'.2 → ∃ z ∈ L, COccurs J z.2 := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    have perm := (fuseSplit_spec hs).1
    intro z' hz' h
    rcases List.mem_cons.mp hz' with rfl | hz'
    · rcases island_fuseNodes e0 addr _ _ x y J h hJ with h | h
      · exact ⟨x, perm.symm.subset List.mem_cons_self, h⟩
      · exact ⟨y, perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
    · exact ⟨z', perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz')), h⟩
  · split
    · rename_i p x rest hs
      have perm := (capSplit_spec hs).1
      intro z' hz' h
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact ⟨x, perm.symm.subset List.mem_cons_self,
          island_capLoop e0 addr _ _ x (hL x (perm.symm.subset List.mem_cons_self)) J h hJ⟩
      · exact ⟨z', perm.symm.subset (List.mem_cons_of_mem _ hz'), h⟩
    · exact fun z' hz' h => ⟨z', hz', h⟩

/-- An island inside an eliminated node lies inside some original node. -/
theorem island_eliminate {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (J : CExpr S)
    (hJ : isIslandC closeL J = true) :
    ∀ (k : ℕ) (L : List (List (ℕ × Bool) × CExpr S)), NodesNotTable L →
      ∀ z' ∈ eliminate e0 addr k L, COccurs J z'.2 → ∃ z ∈ L, COccurs J z.2
  | 0, _, _, z', hz', h => ⟨z', hz', h⟩
  | k + 1, L, hL, z', hz', h => by
      obtain ⟨z'', hz'', h''⟩ := island_eliminate e0 addr J hJ k _ (nodesNotTable_elimStep e0 addr hL) z' hz' h
      exact island_elimStep e0 addr hL J hJ z'' hz'' h''

/-- An island inside the closed nodes lies inside some node. -/
theorem island_closeNodes {closeL : ℕ → Bool} (e0 : ℕ) (J : CExpr S) (hJ : isIslandC closeL J = true) :
    ∀ L : List (List (ℕ × Bool) × CExpr S), COccurs J (closeNodes e0 L) → ∃ z ∈ L, COccurs J z.2
  | [], h => (false_of_island_tableFree h trivial hJ).elim
  | x :: rest, h => by
      rw [closeNodes] at h
      rcases island_tensor h hJ with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨z, hz, h'⟩ := island_closeNodes e0 J hJ rest h
        exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩

/-- **The island cores of a compressed expression are those of its node expressions**, when no node expression is a
bare table. -/
theorem island_compress {closeL : ℕ → Bool} (e0 : ℕ) (addr : ℕ → ℕ) (k : ℕ) (m : Macro)
    (expr : MacroVertex → CExpr S) (hexpr : ∀ v ∈ m.2.2, CNotTable (expr v)) (J : CExpr S)
    (hJ : isIslandC closeL J = true) (h : COccurs J (closeNodes e0 (eliminate e0 addr k (drawingNodes m expr)))) :
    ∃ v ∈ m.2.2, COccurs J (expr v) := by
  obtain ⟨z', hz', h'⟩ := island_closeNodes e0 J hJ _ h
  have hL : NodesNotTable (drawingNodes m expr) := by
    intro z hz
    unfold drawingNodes at hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact hexpr v hv
  obtain ⟨z, hz, h''⟩ := island_eliminate e0 addr J hJ k _ hL z' hz' h'
  unfold drawingNodes at hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact ⟨v, hv, h''⟩

/-! ## The owners with compiled caps -/

/-- **Every cap word of a recipe satisfies `P`.** -/
def AllCaps (P : ℕ → Prop) : SymPlGH.Record.Direct.Expr → Prop
  | .cap w => P w
  | .comp f g => AllCaps P f ∧ AllCaps P g
  | .tensor f g => AllCaps P f ∧ AllCaps P g
  | _ => True

/-- **The cap words inside the island cores of a recipe satisfy `P`**: after every closure coupon composed first, every
cap word of the rest of the composite. -/
def IslandCapsUncut (closeL : ℕ → Bool) (P : ℕ → Prop) : SymPlGH.Record.Direct.Expr → Prop
  | .comp f g => (∀ l s t, f = .coupon l s t → closeL l = true → AllCaps P g) ∧ IslandCapsUncut closeL P f ∧
      IslandCapsUncut closeL P g
  | .tensor f g => IslandCapsUncut closeL P f ∧ IslandCapsUncut closeL P g
  | _ => True

/-- **A recipe without closure coupons.** -/
def NoCloseCoupon (closeL : ℕ → Bool) : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l _ _ => closeL l = false
  | .comp f g => NoCloseCoupon closeL f ∧ NoCloseCoupon closeL g
  | .tensor f g => NoCloseCoupon closeL f ∧ NoCloseCoupon closeL g
  | _ => True

section Owners

variable {ra : ℕ → ℕ} {cpC cp : ℕ → ℕ → ℕ → CExpr S} {capC : ℕ → CExpr S}

/-- With the plain caps at the cap words satisfying `P`, the translation of a recipe all of whose cap words satisfy `P`
is the plain translation. -/
theorem translateRecipeCut_eq_of_allCaps (hcp : ∀ l s t, cpC l (ra s) (ra t) = cp l (ra s) (ra t)) {P : ℕ → Prop}
    (hP : ∀ w, P w → capC w = .cap (ra w, false)) :
    ∀ r, AllCaps P r → translateRecipeCut ra cpC capC r = translateRecipeAt ra cp r
  | .coupon l s t, _ => hcp l s t
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap w, h => hP w h
  | .comp f g, h => by
      simp only [translateRecipeCut, translateRecipeAt, translateRecipeCut_eq_of_allCaps hcp hP f h.1,
        translateRecipeCut_eq_of_allCaps hcp hP g h.2]
  | .tensor f g, h => by
      simp only [translateRecipeCut, translateRecipeAt, translateRecipeCut_eq_of_allCaps hcp hP f h.1,
        translateRecipeCut_eq_of_allCaps hcp hP g h.2]

/-- A composite headed by a non-table is not an island. -/
theorem isIslandC_comp_of_notTable {closeL : ℕ → Bool} {c : CExpr S} (hc : CNotTable c) (U : CExpr S) :
    isIslandC closeL (.comp c U) = false := by
  rcases h : isIslandC closeL (.comp c U) with _ | _
  · rfl
  · obtain ⟨l, s, t, U', e, -⟩ := isIslandC_eq_true h
    injection e with e₁
    exact (hc l s t e₁).elim

/-- A table-free expression is not a table. -/
theorem cNotTable_of_tableFree {c : CExpr S} (hc : CTableFree c) : CNotTable c := by
  intro l s t e
  subst e
  exact hc

/-- **The island cores of an owner with the compiled caps are those of the owner with the plain
caps** (Lemmas 14.34 and 14.37), when its coupons are read alike, every compiled cap is free of
tables, and the cap words inside its island
cores keep the plain cap. -/
theorem island_translateRecipeCut {closeL : ℕ → Bool} (hcp : ∀ l s t, cpC l (ra s) (ra t) = cp l (ra s) (ra t))
    (hcpT : ∀ l s t l' s' t', cp l (ra s) (ra t) = .table l' s' t' → l' = l) (hcapT : ∀ w, CTableFree (capC w))
    {P : ℕ → Prop} (hP : ∀ w, P w → capC w = .cap (ra w, false)) (J : CExpr S) (hJ : isIslandC closeL J = true) :
    ∀ r, IslandCapsUncut closeL P r → COccurs J (translateRecipeCut ra cpC capC r) →
      COccurs J (translateRecipeAt ra cp r)
  | .coupon l s t, _, h => by
      have e : translateRecipeCut ra cpC capC (.coupon l s t) = translateRecipeAt ra cp (.coupon l s t) := hcp l s t
      rw [e] at h
      exact h
  | .identity _, _, h => (false_of_island_tableFree h trivial hJ).elim
  | .cup _, _, h => (false_of_island_tableFree h trivial hJ).elim
  | .cap w, _, h => (false_of_island_tableFree h (hcapT w) hJ).elim
  | .tensor f g, hu, h => by
      rcases island_tensor h hJ with h' | h'
      · exact .tens_l (island_translateRecipeCut hcp hcpT hcapT hP J hJ f hu.1 h')
      · exact .tens_r (island_translateRecipeCut hcp hcpT hcapT hP J hJ g hu.2 h')
  | .comp f g, hu, h => by
      rcases h.comp_inv with e | h' | h'
      · subst e
        cases f with
        | coupon l s t =>
            have hJ' : isIslandC closeL (.comp (cp l (ra s) (ra t)) (translateRecipeCut ra cpC capC g)) = true := by
              rw [← hcp l s t]
              exact hJ
            obtain ⟨l', s', t', U, e', hl'⟩ := isIslandC_eq_true hJ'
            injection e' with e₁
            have hll : l' = l := hcpT l s t l' s' t' e₁
            subst hll
            have hg := translateRecipeCut_eq_of_allCaps hcp hP g (hu.1 l' s t rfl hl')
            change COccurs (.comp (cpC l' (ra s) (ra t)) (translateRecipeCut ra cpC capC g))
              (.comp (cp l' (ra s) (ra t)) (translateRecipeAt ra cp g))
            rw [hcp l' s t, hg]
            exact .refl
        | identity w => exact absurd hJ (by simp [translateRecipeCut, isIslandC])
        | cup w => exact absurd hJ (by simp [translateRecipeCut, isIslandC])
        | cap w =>
            rw [translateRecipeCut, isIslandC_comp_of_notTable (cNotTable_of_tableFree (hcapT w))] at hJ
            exact absurd hJ Bool.false_ne_true
        | comp a b => exact absurd hJ (by simp [translateRecipeCut, isIslandC])
        | tensor a b => exact absurd hJ (by simp [translateRecipeCut, isIslandC])
      · exact .compL (island_translateRecipeCut hcp hcpT hcapT hP J hJ f hu.2.1 h')
      · exact .compR (island_translateRecipeCut hcp hcpT hcapT hP J hJ g hu.2.2 h')

end Owners

/-! ## The coupons of an owner on the words of the drawing -/

section Coupons

/-- The concatenation spine of an address of the program is unchanged by appending. -/
theorem catSpine_append (P m : WordProgram) : ∀ (f a : ℕ), a < P.length → catSpine (P ++ m) f a = catSpine P f a
  | 0, _, _ => rfl
  | f + 1, a, ha => by
      simp only [catSpine]
      rw [List.getD_append _ _ _ _ ha]
      split
      · rename_i c r _
        split_ifs with hcr
        · rw [catSpine_append P m f r (lt_trans hcr.2 ha)]
        · rfl
      · rfl
      · rfl

/-- The spine pieces of an address of the program are unchanged by appending. -/
theorem spinePieces_append (P m₁ m₂ : WordProgram) {a : ℕ} (ha : a < P.length) :
    spinePieces (P ++ m₁) a = spinePieces (P ++ m₂) a := by
  unfold spinePieces
  rw [catSpine_append P m₁ _ a ha, catSpine_append P m₂ _ a ha]
  exact catSpine_fuel P a _ _ (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)

/-- Fresh pieces of addresses of the program are unchanged by appending. -/
theorem zipWith_freshPiece_append (rl : Letter → Fin n) (P m₁ m₂ : WordProgram) :
    ∀ (flags : List Bool) (pieces : List ℕ), (∀ c ∈ pieces, c < P.length) →
      List.zipWith (freshPiece (S := S) rl (P ++ m₁)) flags pieces =
        List.zipWith (freshPiece (S := S) rl (P ++ m₂)) flags pieces
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: flags, c :: pieces, h => by
      simp only [List.zipWith_cons_cons]
      rw [zipWith_freshPiece_append rl P m₁ m₂ flags pieces fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]
      congr 1
      unfold freshPiece
      rw [WordProgram.word_append P m₁ (h c List.mem_cons_self), WordProgram.word_append P m₂ (h c List.mem_cons_self)]

/-- **A coupon of an owner is read alike on two programs extending a common program**, at addresses of the common
program: its occurrence, the readers of its read inputs and fresh outputs and the leg of a decoder read only nodes at
most its addresses. -/
theorem couponExpr_append (NT : NodeTables S) (P m₁ m₂ : WordProgram) (l : ℕ) {s t : ℕ} (hs : s < P.length)
    (ht : t < P.length) : couponExpr NT (P ++ m₁) l s t = couponExpr NT (P ++ m₂) l s t := by
  have hw : ∀ i, i < P.length → (P ++ m₁).word i = (P ++ m₂).word i := fun i hi => by
    rw [WordProgram.word_append P m₁ hi, WordProgram.word_append P m₂ hi]
  have hfresh : freshReadOf NT (P ++ m₁) l s t = freshReadOf NT (P ++ m₂) l s t := by
    unfold freshReadOf pieceFlags
    rw [spinePieces_append P m₁ m₂ hs, spinePieces_append P m₁ m₂ ht,
      zipWith_freshPiece_append NT.readLetter P m₁ m₂ _ (spinePieces (P ++ m₂) t) fun c hc =>
        lt_of_le_of_lt (le_of_mem_catSpine _ _ _ c hc) ht]
  have hin : inReadOf NT (P ++ m₁) l s t = inReadOf NT (P ++ m₂) l s t := by
    unfold inReadOf pieceInFlags
    rw [hfresh, spinePieces_append P m₁ m₂ hs, spinePieces_append P m₁ m₂ ht,
      zipWith_freshPiece_append NT.readLetter P m₁ m₂ _ (spinePieces (P ++ m₂) s) fun c hc =>
        lt_of_le_of_lt (le_of_mem_catSpine _ _ _ c hc) hs]
  have htab : tableExpr NT (P ++ m₁) l s t = tableExpr NT (P ++ m₂) l s t := by
    unfold tableExpr
    rw [hfresh]
  have hdec : ∀ k, decoderLeg NT (P ++ m₁) l t k = decoderLeg NT (P ++ m₂) l t k := by
    intro k
    unfold decoderLeg
    rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ ht]
    split_ifs with hd
    · generalize P.getD t .empty = node
      cases node <;> try rfl
      rename_i c r
      cases (S.output k).getLast? <;> try rfl
      rename_i x
      by_cases hr : r < t
      · simp only [hw r (lt_trans hr ht)]
      · simp [hr]
    · rfl
  unfold couponExpr
  rw [hin, htab, hw s hs, hw t ht]
  simp only [hdec]

/-- The program of a compilation extends the erased program. -/
theorem compressWords_extends (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState)
    (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    ∃ m, compressWords progOf addrOf p = eraseDecorated (progOf p) ++ m := by
  obtain ⟨extra, e⟩ := (compressDeco_spec progOf addrOf p starts).1
  unfold compressWords eraseDecorated
  rw [e, List.append_assoc, List.mapIdx_append]
  exact ⟨_, rfl⟩

/-- Erasing an extension extends the erased program. -/
theorem eraseDecorated_extends {ps qs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) :
    ∃ m, eraseDecorated qs = eraseDecorated ps ++ m := by
  obtain ⟨extra, rfl⟩ := h
  unfold eraseDecorated
  rw [List.mapIdx_append]
  exact ⟨_, rfl⟩

end Coupons

/-! ## The tables of the island cores -/

section Tables

/-- The tables of a compressed expression read at addresses below `N`. -/
def CTablesBelow (N : ℕ) : CExpr S → Prop
  | .table _ _ t => t.1 < N
  | .comp f g => CTablesBelow N f ∧ CTablesBelow N g
  | .tensor f g => CTablesBelow N f ∧ CTablesBelow N g
  | _ => True

/-- Tables below a bound pass to subexpressions. -/
theorem CTablesBelow.of_occurs {N : ℕ} {J c : CExpr S} (h : COccurs J c) (hc : CTablesBelow N c) :
    CTablesBelow N J := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih hc.1
  | compR _ ih => exact ih hc.2
  | tens_l _ ih => exact ih hc.1
  | tens_r _ ih => exact ih hc.2

/-- A tensor of table-free expressions is table free. -/
theorem cTableFree_tensorList : ∀ (cs : List (CExpr S)) {r : CExpr S}, (∀ c ∈ cs, CTableFree c) →
    tensorList cs = some r → CTableFree r
  | [], _, _, h => by simp [tensorList] at h
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self,
        cTableFree_tensorList (c' :: cs) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hr'⟩

/-- Fresh pieces are table free. -/
theorem cTableFree_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (flags : List Bool) (pieces : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) flags pieces,
      CTableFree c
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: flags, x :: pieces, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · unfold freshPiece
        split_ifs
        · exact ⟨trivial, trivial⟩
        · exact trivial
      · exact cTableFree_zipWith_freshPiece rl ws flags pieces c h

/-- **The readers of the read inputs of a table hold no table.** -/
theorem cTableFree_inReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : CTableFree ri := by
  unfold inReadOf at h
  split at h
  · cases h
  · split_ifs at h
    exact cTableFree_tensorList _ (cTableFree_zipWith_freshPiece _ _ _ _) h

/-- A coupon expression that is a table is a table at its label. -/
theorem couponExpr_table {NT : NodeTables S} {ws : WordProgram} {l s t l' : ℕ} {s' t' : ℕ × Bool}
    (h : couponExpr NT ws l s t = .table l' s' t') : l' = l := by
  unfold couponExpr at h
  split_ifs at h
  · split at h
    · cases h
    · unfold tableExpr at h
      split at h
      · cases h
      · injection h with h₁
        exact h₁.symm
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h

end Tables

/-! ## The nodes of a state -/

section Nodes

variable {K : Type} [Field K] [StarRing K]

/-- Adding reads keeps an expression from being a table. -/
theorem cNotTable_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {c : CExpr S}, CNotTable c →
      CNotTable (withReads letter endOf e0 addr row pieces c)
  | [], _, hc => hc
  | st :: rest, c, hc => by
      unfold withReads
      rw [List.foldl_cons]
      by_cases hp : readPort endOf st ∈ row
      · rw [ite_eq_left hp]
        exact cNotTable_withReads letter endOf e0 addr row rest fun _ _ _ e => by cases e
      · rw [ite_eq_right hp]
        exact cNotTable_withReads letter endOf e0 addr row rest hc

/-- **A coupon node is free of tables** when the nodes of list `1` are identities. -/
theorem cTableFree_nodeExpr_inl (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false)) (l : ℕ) (row : List (ℕ × Bool)) :
    CTableFree (nodeExpr NT T ws₀ ws addr ra (.inl l, row)) := by
  unfold nodeExpr
  dsimp only
  split_ifs
  · rw [hNT]
    trivial
  · split
    · exact ⟨trivial, trivial, trivial⟩
    · trivial

end Nodes

/-! ## The island cores of the route with the readers at the cuts -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L' : PlanarCounting.Statement.ExactFieldPresentation} [StarRing L'.K]
  (f : ℂ → L'.K) (conj : L'.K →+* L'.K) (T : ReplayTable L'.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ))

omit [StarRing L'.K] in
/-- The words of the drawing are those of the program with the cuts. -/
theorem routeWords_cut_extends (p : MacroState) :
    (∃ m, compressWords drawingProg drawingAddr p = eraseDecorated (drawingProg p) ++ m) ∧
      ∃ m, routeWordsC cutsOf p = eraseDecorated (drawingProg p) ++ m := by
  refine ⟨compressWords_extends drawingProg drawingAddr p fun s _ => (drawingProg_spec p s.1).1, ?_⟩
  obtain ⟨m₁, e₁⟩ := compressWords_extends (drawingProgCut fun _ => cutsOf p) drawingAddr p
    (starts_drawingProgCut (fun _ => cutsOf p) p)
  obtain ⟨m₂, e₂⟩ := eraseDecorated_extends (drawingProgCut_spec (fun _ => cutsOf p) p).1
  refine ⟨m₂ ++ m₁, ?_⟩
  change compressWords (drawingProgCut fun _ => cutsOf p) drawingAddr p = _
  rw [e₁, e₂, List.append_assoc]

end EvenDatumCore

end SymPlGH.Record.Direct
