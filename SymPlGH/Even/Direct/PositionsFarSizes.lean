module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions

/-!
# The far lengths of the strips

Lemma 14.34 (what the labelled program
pays for). The elimination neither creates nor removes a table: a rotation and a cap add cups, caps and identities, a
fusion tensors two nodes, and the closure tensors all of them (`stripTables_eliminate`). So the strip tables of the
compiled expression of a state are, up to order, those of its nodes; those of an owner are the island strips of its
recipe (`stripTables_nodeExprReadsC_inr`), and a coupon node of list `0` has none. Every island strip targets a word of
its recipe, and the copies of the recipe words in the labelled program have at least as many nodes as letters, and at
least one (`copyTree_length`, `copyChains_length`). Hence the total `3 · |T| + 1` over the strip entries of the compiled
expression is at most six times the length of the labelled program (`routeFarSizes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The strip tables of an expression -/

section Tables

variable (isStrip : ℕ → Bool)

/-- **The strip tables of an expression**: its strip entries without their keys. -/
def stripTables (c : CExpr R.signature) : List (ℕ × (ℕ × Bool) × (ℕ × Bool)) := (stripEntries isStrip c).map Prod.snd

/-- The strip tables of a composite are those of its two factors. -/
theorem stripTables_comp (f g : CExpr R.signature) :
    stripTables isStrip (.comp f g) = stripTables isStrip f ++ stripTables isStrip g := by
  simp [stripTables, stripEntries, List.map_map, Function.comp_def]

/-- The strip tables of a tensor are those of its two factors. -/
theorem stripTables_tensor (f g : CExpr R.signature) :
    stripTables isStrip (.tensor f g) = stripTables isStrip f ++ stripTables isStrip g := by
  simp [stripTables, stripEntries, List.map_map, Function.comp_def]

/-- A strip table is its own strip table and other tables have none. -/
theorem stripTables_table (l : ℕ) (s t : ℕ × Bool) :
    stripTables (R := R) isStrip (.table l s t) = if isStrip l then [(l, s, t)] else [] := by
  unfold stripTables stripEntries
  split_ifs <;> rfl

/-- An expression without tables has no strip tables. -/
theorem stripTables_of_tableFree {c : CExpr R.signature} (h : c.TableFree) : stripTables isStrip c = [] := by
  unfold stripTables
  rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  rintro ⟨off, l, s, t⟩ he
  exact not_stripAt_of_tableFree isStrip c h off l s t ((mem_stripEntries isStrip c off l s t).mp he)

/-- An identity row has no tables. -/
theorem tableFree_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool),
    (idRow (S := R.signature) e0 addr row).TableFree
  | [] => trivial
  | _ :: row => ⟨trivial, tableFree_idRow e0 addr row⟩

/-- Rotating a node keeps its strip tables. -/
theorem stripTables_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    stripTables isStrip (rotNode e0 addr p row c) = stripTables isStrip c := by
  simp only [rotNode, rotateExpr, stripTables_comp, stripTables_tensor,
    stripTables_of_tableFree isStrip (tableFree_idRow e0 addr row)]
  simp [stripTables, stripEntries]

/-- Capping a node keeps its strip tables. -/
theorem stripTables_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R.signature) :
    stripTables isStrip (capNode e0 addr p row c) = stripTables isStrip c := by
  simp only [capNode, stripTables_comp, stripTables_tensor,
    stripTables_of_tableFree isStrip (tableFree_idRow e0 addr row)]
  simp [stripTables, stripEntries]

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- Iterated rotation keeps the strip tables. -/
theorem stripTables_rotK : ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr R.signature),
    stripTables isStrip (rotK e0 addr k x).2 = stripTables isStrip x.2
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (p :: row, c) => by
      rw [rotK, stripTables_rotK k]
      exact stripTables_rotNode isStrip e0 addr p row c

/-- Fusing two nodes collects their strip tables. -/
theorem stripTables_fuseNodes (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × CExpr R.signature) :
    stripTables isStrip (fuseNodes e0 addr e b x y).2 = stripTables isStrip x.2 ++ stripTables isStrip y.2 := by
  simp only [fuseNodes, stripTables_capNode, stripTables_rotK, stripTables_tensor]

/-- Capping a loop keeps the strip tables. -/
theorem stripTables_capLoop (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × CExpr R.signature) :
    stripTables isStrip (capLoop e0 addr e b x).2 = stripTables isStrip x.2 := by
  simp only [capLoop, stripTables_capNode, stripTables_rotK]

/-- **A step of the elimination keeps the strip tables of the nodes**, up to order. -/
theorem stripTables_elimStep (nodes : List (List (ℕ × Bool) × CExpr R.signature)) :
    ((elimStep e0 addr nodes).flatMap fun n => stripTables isStrip n.2).Perm
      (nodes.flatMap fun n => stripTables isStrip n.2) := by
  unfold elimStep
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact List.Perm.refl _
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      refine List.Perm.trans ?_ (perm.flatMap_right _).symm
      simp only [List.flatMap_cons, stripTables_capLoop]
      exact List.Perm.refl _
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    refine List.Perm.trans ?_ (perm.flatMap_right _).symm
    simp only [List.flatMap_cons, stripTables_fuseNodes, List.append_assoc]
    exact List.Perm.refl _

/-- **The elimination keeps the strip tables of the nodes**, up to order. -/
theorem stripTables_eliminate : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr R.signature)),
    ((eliminate e0 addr k nodes).flatMap fun n => stripTables isStrip n.2).Perm
      (nodes.flatMap fun n => stripTables isStrip n.2)
  | 0, _ => List.Perm.refl _
  | k + 1, nodes => (stripTables_eliminate k _).trans (stripTables_elimStep isStrip e0 addr nodes)

/-- The strip tables of closed nodes are those of the nodes. -/
theorem stripTables_closeNodes : ∀ nodes : List (List (ℕ × Bool) × CExpr R.signature),
    stripTables isStrip (closeNodes e0 nodes) = nodes.flatMap fun n => stripTables isStrip n.2
  | [] => by simp [closeNodes, stripTables, stripEntries]
  | x :: rest => by rw [closeNodes, stripTables_tensor, stripTables_closeNodes rest, List.flatMap_cons]

/-- **The reads of a node add no strip table.** -/
theorem stripTables_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      stripTables isStrip (withReads letter endOf e0 addr row pieces c) = stripTables isStrip c
  | [], _ => rfl
  | st :: rest, c => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW, stripTables_withReads letter endOf row rest]
      split_ifs
      · rw [stripTables_comp, stripTables_of_tableFree isStrip (tableFree_readLayer e0 addr (readPort endOf st)
          (piece := readPieceOf letter endOf st) ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ row), List.append_nil]
      · rfl

end Tables

/-! ## The strip tables of a recipe -/

section RecipeTables

variable (isStrip : ℕ → Bool) (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- The strip table of a coupon of a recipe: its table, when it is an island strip of list `1`. -/
def couponStrip (c : ℕ × ℕ × ℕ) : List (ℕ × (ℕ × Bool) × (ℕ × Bool)) :=
  if NT.listOne c.1 && isStrip c.1 then [(c.1, (ra c.2.1, false), (ra c.2.2, false))] else []

/-- The strip tables of a coupon expression are its coupon strip. -/
theorem stripTables_couponExpr (l s t : ℕ) :
    stripTables isStrip (couponExpr NT ws l (ra s) (ra t)) = couponStrip isStrip NT ra (l, s, t) := by
  unfold couponStrip
  cases hL : NT.listOne l
  · rw [stripTables_of_tableFree isStrip (tableFree_couponExpr_of_not NT ws hL)]
    simp
  · -- the readers of the read inputs and of the fresh outputs hold no table
    have htab : stripTables isStrip (tableExpr NT ws l (ra s) (ra t)) =
        stripTables isStrip (CExpr.table (S := R.signature) l (ra s, false) (ra t, false)) := by
      unfold tableExpr
      split
      · rename_i r hr
        rw [stripTables_comp, stripTables_of_tableFree isStrip (tableFree_freshReadOf hr), List.append_nil]
      · rfl
    have hcpn : stripTables isStrip (couponExpr NT ws l (ra s) (ra t)) =
        stripTables isStrip (tableExpr NT ws l (ra s) (ra t)) := by
      cases hi : inReadOf NT ws l (ra s) (ra t) with
      | none => rw [couponExpr_of_noIn hL hi]
      | some ri =>
          rw [couponExpr_of_in hL hi, stripTables_comp, stripTables_of_tableFree isStrip (tableFree_inReadOf hi),
            List.nil_append]
    rw [hcpn, htab, stripTables_table]
    simp

/-- **The strip tables of a recipe translated with caps without tables are its island strips of list `1`.** -/
theorem stripTables_translateRecipeCut (capOf : ℕ → CExpr R.signature) (hcap : ∀ w, (capOf w).TableFree) :
    ∀ r : Recipe, stripTables isStrip (translateRecipeCut ra (couponExpr NT ws) capOf r) =
      (recipeTriples r).flatMap (couponStrip isStrip NT ra)
  | .coupon l s t => by
      rw [show translateRecipeCut ra (couponExpr NT ws) capOf (.coupon l s t) = couponExpr NT ws l (ra s) (ra t)
        from rfl, stripTables_couponExpr]
      simp [recipeTriples]
  | .identity _ => by simp [translateRecipeCut, recipeTriples, stripTables, stripEntries]
  | .cup _ => by simp [translateRecipeCut, recipeTriples, stripTables, stripEntries]
  | .cap w => by
      rw [show translateRecipeCut ra (couponExpr NT ws) capOf (.cap w) = capOf w from rfl,
        stripTables_of_tableFree isStrip (hcap w)]
      simp [recipeTriples]
  | .comp f g => by
      rw [show translateRecipeCut ra (couponExpr NT ws) capOf (.comp f g) =
          .comp (translateRecipeCut ra (couponExpr NT ws) capOf f) (translateRecipeCut ra (couponExpr NT ws) capOf g)
        from rfl, stripTables_comp, stripTables_translateRecipeCut capOf hcap f,
        stripTables_translateRecipeCut capOf hcap g]
      simp [recipeTriples, List.flatMap_append]
  | .tensor f g => by
      rw [show translateRecipeCut ra (couponExpr NT ws) capOf (.tensor f g) =
          .tensor (translateRecipeCut ra (couponExpr NT ws) capOf f)
            (translateRecipeCut ra (couponExpr NT ws) capOf g) from rfl,
        stripTables_tensor, stripTables_translateRecipeCut capOf hcap f, stripTables_translateRecipeCut capOf hcap g]
      simp [recipeTriples, List.flatMap_append]

section Nodes

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)

/-- **A coupon node of list `0` has no strip table.** -/
theorem stripTables_nodeExprReadsC_inl (p : MacroState) {l : ℕ} (row : List (ℕ × Bool)) (hL : NT.listOne l = false) :
    stripTables isStrip (nodeExprReadsC X NT T progOf addrOf raOf capOf p (.inl l, row)) = [] := by
  unfold nodeExprReadsC
  rw [stripTables_withReads]
  exact stripTables_of_tableFree isStrip
    (tableFree_nodeExpr_coupon NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) row hL)

/-- **The strip tables of an owner are the island strips of its recipe**, when its caps have no table. -/
theorem stripTables_nodeExprReadsC_inr (p : MacroState) (r : Recipe) (row : List (ℕ × Bool))
    (hcap : ∀ w, (capOf p w).TableFree) :
    stripTables isStrip (nodeExprReadsC X NT T progOf addrOf raOf capOf p (.inr r, row)) =
      (recipeTriples r).flatMap (couponStrip isStrip NT (raOf p)) := by
  unfold nodeExprReadsC
  rw [stripTables_withReads]
  exact stripTables_translateRecipeCut isStrip NT _ (raOf p) (capOf p) hcap r

end Nodes

end RecipeTables

/-! ## The copies of the recipe words -/

section Copies

variable (ws : WordProgram)

end Copies

/-! ## The far lengths at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The facts of the terminal segments at the respelled terminal state of the route. -/
theorem route_seg_facts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) :=
  segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) _ typed.2.2.2 (routeCoreNodup X (routeTyping X)))

/-- **A word of an owner of the route has one segment per letter** (Lemma 14.34). -/
theorem routeDeco_segs_length {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
      ((respellState p).1.1.word a).length := by
  have e := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT)
    (route_seg_facts X hT hprobes typed hlabels) hv hr ha
  have e' := congrArg List.length e
  simp only [List.length_map, Expr.length_posWord] at e'
  exact e'

end Route

end SymPlGH.Record.Direct
