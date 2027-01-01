module

public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.CapsOutCores
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Typed.TypedCoreSummed

/-!
# The caps at the blocks of a compiled expression close words off the rails

See Section 14: the rails are never selected at a block, and the enlarged leaf of a decoder closes the dual strand
between the two rails, inside the island core.

The caps of a compressed expression outside its island cores close words off the rails (`CExpr.CapsOffRailsC`). Then
at every block of the walk a cap closes a word off the rails (`blocksFit_capsOff`, the condition `CapOffQ` at the
blocks), and so it reads slots or closes the empty word (`hcapR_of_capOff`): the cap of a nonempty word off the rails
is its read cap.

The property is carried through the compile. A coupon of a recipe, a fresh piece and the read layers of the cuts hold
no cap, so a compiled recipe has its caps outside the cores off the rails when the recipe has (`capsOffRailsC_recipeC`,
from `Expr.CapsOff`, the island cores of the recipe becoming island cores of the expression). The readers of the
strand starts hold no cap (`capsOffRailsC_withReads`). The elimination of the drawing caps only the words of ribbons of
the rows: a rotation caps the word of its first port, a fusion and a loop the word of the ribbon they close
(`capsOffRailsC_rotK`, `capsOffRailsC_fuseNodes`, `capsOffRailsC_capLoop`). So the compressed expression of a state has
its caps outside the cores off the rails when its nodes have and the words of the ribbons of their rows are off the
rails (`capsOffRailsC_compressReplayC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Caps

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (ws : WordProgram) (rail : Letter → Bool)

/-- **The caps of a compressed expression outside its island cores close words off the rails** (Section 14): at
every cap not inside a composite passing the island test, no letter of the word is a rail letter. -/
def CExpr.CapsOffRailsC : CExpr S → Prop
  | .comp f g => isIslandC (.comp f g) = true ∨ (CExpr.CapsOffRailsC f ∧ CExpr.CapsOffRailsC g)
  | .tensor f g => CExpr.CapsOffRailsC f ∧ CExpr.CapsOffRailsC g
  | .cap q => ∀ a ∈ portWordAt ws q, rail a = false
  | _ => True

/-- **The condition at the blocks of a cap off the rails** (Section 14): a cap at a block closes a word off the
rails. -/
def CapOffQ {H : Type} {d : ℕ} (s : CExpr S) (_y : List (Fin d)) (_off : ℕ) (_ρ : H) : Prop :=
  ∀ q, s = .cap q → ∀ a ∈ portWordAt ws q, rail a = false

/-- The trivial condition holds at every node. -/
theorem nodesFit_true {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP (fun _ _ _ _ => True) c y off ρ
  | .comp f g, _, _, _ => ⟨trivial, nodesFit_true outP f _ _ _, nodesFit_true outP g _ _ _⟩
  | .tensor f g, _, _, _ => ⟨trivial, nodesFit_true outP f _ _ _, nodesFit_true outP g _ _ _⟩
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .table _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial

/-- **The caps at the blocks of the walk close words off the rails** (Section 14) when the caps outside the island
cores do: the walk reaches the caps outside the island cores only. -/
theorem blocksFit_capsOff {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H) (carries : Fin S.coupons → Bool) :
    ∀ c : CExpr S, CExpr.CapsOffRailsC isIslandC ws rail c → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H),
      BlocksFit outP carries isIslandC (CapOffQ ws rail) (fun _ _ _ _ => True) c y off ρ
  | .comp f g, h, y, off, ρ => by
      simp only [BlocksFit]
      split_ifs with hi ho
      · exact nodesFit_true outP _ _ _ _
      · intro q hq
        cases hq
      · rcases h with h | ⟨hf, hg⟩
        · exact absurd h hi
        · exact ⟨blocksFit_capsOff outP carries f hf _ _ _, blocksFit_capsOff outP carries g hg _ _ _⟩
  | .tensor f g, h, _, _, _ => ⟨blocksFit_capsOff outP carries f h.1 _ _ _, blocksFit_capsOff outP carries g h.2 _ _ _⟩
  | .cap q, h, _, _, _ => fun q' hq' => by
      cases hq'
      exact h
  | .occ _, _, _, _, _ => fun _ hq => by cases hq
  | .read _, _, _, _, _ => fun _ hq => by cases hq
  | .select _, _, _, _, _ => fun _ hq => by cases hq
  | .table _ _ _, _, _, _, _ => fun _ hq => by cases hq
  | .identity _, _, _, _, _ => fun _ hq => by cases hq
  | .cup _, _, _, _, _ => fun _ hq => by cases hq

end Caps

/-! ## The caps at the blocks read at the lifts -/

section Lifted

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {lo₀ : Letter → Fin R₀.letters}
  (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  {rail : Letter → Bool} (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram)

end Lifted

/-! ## The compiled recipes -/

section Recipes

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (ws : WordProgram) (rail : Letter → Bool)

/-- A tensor of expressions whose caps close words off the rails has the same property. -/
theorem capsOffRailsC_tensorList : ∀ (cs : List (CExpr S)) {c : CExpr S},
    (∀ d ∈ cs, CExpr.CapsOffRailsC isIslandC ws rail d) → tensorList cs = some c →
      CExpr.CapsOffRailsC isIslandC ws rail c
  | [], _, _, h => by simp [tensorList] at h
  | [d], _, hd, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hd d List.mem_cons_self
  | d :: d' :: ds, _, hd, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      exact ⟨hd d List.mem_cons_self,
        capsOffRailsC_tensorList (d' :: ds) (fun e he => hd e (List.mem_cons_of_mem _ he)) hc'⟩

/-- A fresh piece has its caps off the rails. -/
theorem capsOffRailsC_freshPiece (rl : Letter → Fin n) (fresh : Bool) (c : ℕ) :
    CExpr.CapsOffRailsC isIslandC ws rail (freshPiece (S := S) rl ws fresh c) := by
  unfold freshPiece
  split
  · exact Or.inr ⟨trivial, trivial⟩
  · trivial

/-- **A coupon of a recipe holds no cap** (Lemma 14.34): a table with the readers of its inputs and
of its fresh outputs,
or an occurrence read at its outputs. -/
theorem capsOffRailsC_couponExpr (NT : NodeTables S) (l s t : ℕ) :
    CExpr.CapsOffRailsC isIslandC ws rail (couponExpr NT ws l s t) := by
  have hfresh : ∀ {r : CExpr S} (flags : List Bool) (pieces : List ℕ),
      tensorList (List.zipWith (freshPiece NT.readLetter ws) flags pieces) = some r →
        CExpr.CapsOffRailsC isIslandC ws rail r :=
    fun flags pieces h => capsOffRailsC_tensorList isIslandC ws rail _ (fun d hd => by
      obtain ⟨b, q, rfl⟩ := exists_of_mem_zipWith hd
      exact capsOffRailsC_freshPiece isIslandC ws rail _ _ _) h
  have htable : CExpr.CapsOffRailsC isIslandC ws rail (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      unfold freshReadOf at hr
      split at hr
      · exact Or.inr ⟨trivial, hfresh _ _ hr⟩
      · cases hr
    · trivial
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      unfold inReadOf at hri
      split at hri
      · cases hri
      · split at hri
        · exact Or.inr ⟨hfresh _ _ hri, htable⟩
        · cases hri
    · exact htable
  · split
    · split
      · exact Or.inr ⟨trivial, Or.inr ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      · exact Or.inr ⟨trivial, Or.inr ⟨trivial, trivial⟩⟩
    · trivial

/-- **A compiled cap closes the word of its address only**: its read layers hold no cap. -/
theorem capsOffRailsC_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ)
    (hA : ∀ a ∈ portWordAt ws (A, false), rail a = false) :
    ∀ ts : List (ℕ × ℕ × ℕ), CExpr.CapsOffRailsC isIslandC ws rail (cutCap (S := S) letter A ts)
  | [] => hA
  | _ :: ts => Or.inr ⟨⟨trivial, ⟨trivial, ⟨Or.inr ⟨trivial, trivial⟩, trivial⟩⟩⟩,
      capsOffRailsC_cutCap letter A hA ts⟩

/-- **A compiled recipe has its caps outside the island cores off the rails** (Section 14) when the
recipe has, its island cores becoming island cores of the expression, and the compiled word of every cap outside the
cores reading letters of the word of the recipe. -/
theorem capsOffRailsC_recipeC (core : ℕ → Bool) (ws₀ : WordProgram) (NT : NodeTables S) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (hcore : ∀ l s t g, core l = true → isIslandC (.comp (couponExpr NT ws l (ra s) (ra t)) g) = true) :
    ∀ r : Recipe, (∀ w ∈ r.capsOut core, ∀ a ∈ portWordAt ws (ra w, false), a ∈ ws₀.word w) →
      r.CapsOff core ws₀ rail → CExpr.CapsOffRailsC isIslandC ws rail (recipeC NT ws ra cutsAt r)
  | .coupon l s t, _, _ => capsOffRailsC_couponExpr isIslandC ws rail NT l (ra s) (ra t)
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap w, hw, h => by
      have hmem : w ∈ (SymPlGH.Record.Direct.Expr.cap w).capsOut core := List.mem_singleton_self w
      exact capsOffRailsC_cutCap isIslandC ws rail _ _ (fun a ha => h w hmem a (hw w hmem a ha)) _
  | .comp f g, hw, h => by
      by_cases hc : f.coreHead core = true
      · cases f with
        | coupon l s t => exact Or.inl (hcore l s t _ hc)
        | identity _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hc
        | cup _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hc
        | cap _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hc
        | comp _ _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hc
        | tensor _ _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hc
      · have hco : (SymPlGH.Record.Direct.Expr.comp f g).capsOut core = f.capsOut core ++ g.capsOut core := by
          simp [SymPlGH.Record.Direct.Expr.capsOut, hc]
        exact Or.inr ⟨capsOffRailsC_recipeC core ws₀ NT ra cutsAt hcore f
            (fun w hw' => hw w (by rw [hco]; exact List.mem_append_left _ hw'))
            (fun w hw' => h w (by rw [hco]; exact List.mem_append_left _ hw')),
          capsOffRailsC_recipeC core ws₀ NT ra cutsAt hcore g
            (fun w hw' => hw w (by rw [hco]; exact List.mem_append_right _ hw'))
            (fun w hw' => h w (by rw [hco]; exact List.mem_append_right _ hw'))⟩
  | .tensor f g, hw, h => by
      have hco : (SymPlGH.Record.Direct.Expr.tensor f g).capsOut core = f.capsOut core ++ g.capsOut core := rfl
      exact ⟨capsOffRailsC_recipeC core ws₀ NT ra cutsAt hcore f
          (fun w hw' => hw w (by rw [hco]; exact List.mem_append_left _ hw'))
          (fun w hw' => h w (by rw [hco]; exact List.mem_append_left _ hw')),
        capsOffRailsC_recipeC core ws₀ NT ra cutsAt hcore g
          (fun w hw' => hw w (by rw [hco]; exact List.mem_append_right _ hw'))
          (fun w hw' => h w (by rw [hco]; exact List.mem_append_right _ hw'))⟩

/-- The read layer of a row holds no cap when its piece holds none. -/
theorem capsOffRailsC_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr S)
    (hp : CExpr.CapsOffRailsC isIslandC ws rail piece) :
    ∀ row : List (ℕ × Bool), CExpr.CapsOffRailsC isIslandC ws rail (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => ⟨by
      show CExpr.CapsOffRailsC isIslandC ws rail (if q = q0 then piece else .identity (portAt addr q))
      split_ifs
      · exact hp
      · trivial, capsOffRailsC_readLayer e0 addr q0 piece hp row⟩

/-- **The readers of the strand starts of a node hold no cap** (Lemma 14.34). -/
theorem capsOffRailsC_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), CExpr.CapsOffRailsC isIslandC ws rail c →
      CExpr.CapsOffRailsC isIslandC ws rail (withReads letter endOf e0 addr row pieces c)
  | [], _, h => h
  | st :: pieces, c, h => by
      unfold withReads
      rw [List.foldl_cons]
      refine capsOffRailsC_withReads letter endOf e0 addr row pieces _ ?_
      split_ifs
      · have hp : CExpr.CapsOffRailsC isIslandC ws rail (readPieceOf (S := S) letter endOf st) :=
          ⟨trivial, ⟨Or.inr ⟨trivial, trivial⟩, trivial⟩⟩
        exact Or.inr ⟨h, capsOffRailsC_readLayer isIslandC ws rail e0 addr _ _ hp row⟩
      · exact h

end Recipes

/-! ## The elimination of the drawing -/

section Elimination

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (ws : WordProgram) (rail : Letter → Bool)
  (e0 : ℕ) (addr : ℕ → ℕ)

/-- The words of a ribbon in both orientations are off the rails. -/
def RibOff (e : ℕ) : Prop := ∀ b, ∀ a ∈ portWordAt ws (addr e, b), rail a = false

/-- **A node is off the rails at its caps and its ribbons**: its expression has its caps outside the island cores off
the rails, and the words of the ribbons of its row are off the rails. -/
def NodeOff (x : List (ℕ × Bool) × CExpr S) : Prop :=
  CExpr.CapsOffRailsC isIslandC ws rail x.2 ∧ ∀ q ∈ x.1, RibOff ws rail addr q.1

/-- The identity of a row holds no cap. -/
theorem capsOffRailsC_idRow :
    ∀ row : List (ℕ × Bool), CExpr.CapsOffRailsC isIslandC ws rail (idRow (S := S) e0 addr row)
  | [] => trivial
  | _ :: row => ⟨trivial, capsOffRailsC_idRow row⟩

/-- **A rotation caps the word of its first port** (Section 14). -/
theorem capsOffRailsC_rotNode {p : ℕ × Bool} (hp : RibOff ws rail addr p.1) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : CExpr.CapsOffRailsC isIslandC ws rail c) :
    CExpr.CapsOffRailsC isIslandC ws rail (rotNode e0 addr p row c) :=
  Or.inr ⟨Or.inr ⟨trivial, ⟨⟨trivial, hc⟩, trivial⟩⟩,
    ⟨⟨hp p.2, capsOffRailsC_idRow isIslandC ws rail e0 addr row⟩, trivial⟩⟩

/-- **The cap of the two ends of a ribbon caps the word of the ribbon.** -/
theorem capsOffRailsC_capNode {p' : ℕ × Bool} (hp : RibOff ws rail addr p'.1) (row : List (ℕ × Bool))
    {c : CExpr S} (hc : CExpr.CapsOffRailsC isIslandC ws rail c) :
    CExpr.CapsOffRailsC isIslandC ws rail (capNode e0 addr p' row c) :=
  Or.inr ⟨hc, ⟨hp p'.2, capsOffRailsC_idRow isIslandC ws rail e0 addr row⟩⟩

/-- Rotation keeps the nodes off the rails. -/
theorem nodeOff_rotK : ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), NodeOff isIslandC ws rail addr x →
    NodeOff isIslandC ws rail addr (rotK e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      show NodeOff isIslandC ws rail addr (rotK e0 addr k (row ++ [p], rotNode e0 addr p row c))
      refine nodeOff_rotK k _ ⟨capsOffRailsC_rotNode isIslandC ws rail e0 addr (h.2 p List.mem_cons_self) row h.1,
        fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 q (List.mem_cons_of_mem _ hq)
      · rw [List.mem_singleton] at hq
        subst hq
        exact h.2 _ List.mem_cons_self

/-- **The fusion of two nodes caps the word of the ribbon they share.** -/
theorem nodeOff_fuseNodes {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr S}
    (hx : NodeOff isIslandC ws rail addr x) (hy : NodeOff isIslandC ws rail addr y) (he : RibOff ws rail addr e) :
    NodeOff isIslandC ws rail addr (fuseNodes e0 addr e b x y) := by
  have hx' := nodeOff_rotK isIslandC ws rail e0 addr (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodeOff_rotK isIslandC ws rail e0 addr (y.1.idxOf (e, !b)) y hy
  have ht := nodeOff_rotK isIslandC ws rail e0 addr ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e, !b)) y).1,
      .tensor (rotK e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨⟨hx'.1, hy'.1⟩, fun q hq => (List.mem_append.mp hq).elim (hx'.2 q) (hy'.2 q)⟩
  exact ⟨capsOffRailsC_capNode isIslandC ws rail e0 addr he _ ht.1, fun q hq => ht.2 q (List.mem_of_mem_drop hq)⟩

/-- **The cap of a loop caps the word of its ribbon.** -/
theorem nodeOff_capLoop {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr S}
    (hx : NodeOff isIslandC ws rail addr x) (he : RibOff ws rail addr e) :
    NodeOff isIslandC ws rail addr (capLoop e0 addr e b x) := by
  have hx' := nodeOff_rotK isIslandC ws rail e0 addr (x.1.idxOf (e, b)) x hx
  exact ⟨capsOffRailsC_capNode isIslandC ws rail e0 addr he _ hx'.1, fun q hq => hx'.2 q (List.mem_of_mem_drop hq)⟩

/-- **A step of the elimination keeps the nodes off the rails.** -/
theorem nodeOff_elimStep {nodes : List (List (ℕ × Bool) × CExpr S)}
    (h : ∀ x ∈ nodes, NodeOff isIslandC ws rail addr x) :
    ∀ x ∈ elimStep e0 addr nodes, NodeOff isIslandC ws rail addr x := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    obtain ⟨perm, hp, -⟩ := fuseSplit_spec hs
    have hx := h x (perm.symm.subset List.mem_cons_self)
    have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodeOff_fuseNodes isIslandC ws rail e0 addr hx hy (hx.2 p hp)
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      obtain ⟨perm, hp, -⟩ := capSplit_spec hs
      have hx := h x (perm.symm.subset List.mem_cons_self)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodeOff_capLoop isIslandC ws rail e0 addr hx (hx.2 p hp)
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact h

/-- Elimination keeps the nodes off the rails. -/
theorem nodeOff_eliminate : ∀ (k : ℕ) {nodes : List (List (ℕ × Bool) × CExpr S)},
    (∀ x ∈ nodes, NodeOff isIslandC ws rail addr x) → ∀ x ∈ eliminate e0 addr k nodes, NodeOff isIslandC ws rail addr x
  | 0, _, h => h
  | k + 1, _, h => nodeOff_eliminate k (nodeOff_elimStep isIslandC ws rail e0 addr h)

/-- The tensor product of the nodes has its caps off the rails when every node has. -/
theorem capsOffRailsC_closeNodes : ∀ {nodes : List (List (ℕ × Bool) × CExpr S)},
    (∀ x ∈ nodes, CExpr.CapsOffRailsC isIslandC ws rail x.2) →
      CExpr.CapsOffRailsC isIslandC ws rail (closeNodes e0 nodes)
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, capsOffRailsC_closeNodes fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

end Elimination

/-! ## The compressed expression of a state -/

section State

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- **The compressed expression of a state has its caps outside the island cores off the rails** (Section 14) when the
expressions of its nodes have, and the words of the ribbons of their rows are off the rails: the elimination caps
only words of such ribbons. -/
theorem capsOffRailsC_compressReplayC (isIslandC : CExpr S → Bool) (rail : Letter → Bool) (X : CompressedExpansion S)
    (NT : NodeTables S) (T : ReplayTable K) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
    (capOf : MacroState → ℕ → CExpr S) (p : MacroState)
    (hnodes : ∀ v ∈ p.1.2.2, CExpr.CapsOffRailsC isIslandC (compressWords progOf addrOf p) rail
      (nodeExprReadsC X NT T progOf addrOf raOf capOf p v))
    (hrib : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, ∀ b, ∀ a ∈ portWordAt (compressWords progOf addrOf p) (addrOf p q.1, b),
      rail a = false) :
    CExpr.CapsOffRailsC isIslandC (compressWords progOf addrOf p) rail
      (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  unfold compressReplayC
  refine capsOffRailsC_closeNodes isIslandC _ rail _ fun x hx =>
    (nodeOff_eliminate isIslandC _ rail _ (addrOf p) _ ?_ x hx).1
  intro x hx
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact ⟨hnodes v hv, fun q hq b => hrib v hv q hq b⟩

end State

end SymPlGH.Record.Direct
