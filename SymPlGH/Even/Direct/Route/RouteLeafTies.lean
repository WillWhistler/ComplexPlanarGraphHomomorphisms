module

public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLegTies

/-!
# The leg words of the leaves of the compressed expression of a state

Lemma 14.37, read at a respelled state (the respelling gives every occurrence of a
word its own address).

The leaves of the probe evaluator are the leaf coupons and the enlarged leaves of the decoders (`isLeafC`); the two
ports of the leg of an enlarged decoder leaf read words of one length (`LeafTie`). Inside an island core with tied leg
words every node has tied leg words (`leafTie_of_islandCoreCT`): its only enlarged decoder leaves are those of its
form, the other composites having a table first arm or a second arm that is no table (`CompTableFree`). The island
cores of the compressed expression of a state are such island cores when every island of every owner recipe
translates to one (`islandsCT_compressReplayC`), as at a respelled state (`islandCoreCT_of_respell`). Outside the island
cores no table carries a leaf label (`CExpr.CoreTablesIn`), so every leaf of the compressed expression has tied leg
words (`leafTies_of_islandsCT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Cores

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The composites of an expression have second arms that are no tables.** -/
def CompTableFree : CExpr S → Prop
  | .comp f g => (∀ l s t, g ≠ .table l s t) ∧ CompTableFree f ∧ CompTableFree g
  | .tensor f g => CompTableFree f ∧ CompTableFree g
  | _ => True

variable {ws}

/-- Every node of an expression whose composites have second arms that are no tables has tied leg words. -/
theorem leafTie_of_compTableFree {s X : CExpr S} (hX : CompTableFree X) (h : COccurs s X) : LeafTie ws s := by
  revert hX
  induction h with
  | refl =>
      intro hX
      cases s with
      | comp f g => exact leafTie_comp_of_not_table ws hX.1
      | _ => trivial
  | compL _ ih => exact fun hX => ih hX.2.1
  | compR _ ih => exact fun hX => ih hX.2.2
  | tens_l _ ih => exact fun hX => ih hX.1
  | tens_r _ ih => exact fun hX => ih hX.2

/-- The only node of an atom is the atom. -/
theorem COccurs.eq_of_atom {s c : CExpr S} (h : COccurs s c) (h1 : ∀ f g, c ≠ .comp f g)
    (h2 : ∀ f g, c ≠ .tensor f g) : s = c := by
  cases h with
  | refl => rfl
  | compL _ => exact (h1 _ _ rfl).elim
  | compR _ => exact (h1 _ _ rfl).elim
  | tens_l _ => exact (h2 _ _ rfl).elim
  | tens_r _ => exact (h2 _ _ rfl).elim

variable {localL stripL leafL : ℕ → Bool}

/-- **Every node of an enlarged root with tied leg words has tied leg words**: a local coupon and a strip coupon are
first arms that are tables, the enlarged leaf of a decoder has them by its form, and the composites inside the
enlarged leaf of a decoder have second arms that are no tables. -/
theorem leafTie_of_enlargedCT_occurs {U s : CExpr S} (hU : EnlargedCT localL stripL leafL ws U) (hs : COccurs s U) :
    LeafTie ws s := by
  revert hs
  induction hU with
  | node _ _ ih =>
      intro hs
      rcases hs.comp_inv with rfl | h | h
      · exact leafTie_comp_of_not_tensor ws (fun _ _ e => nomatch e)
      · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
        trivial
      · exact ih h
  | tensor _ _ ihf ihg =>
      intro hs
      rcases hs.tensor_inv with rfl | h | h
      · trivial
      · exact ihf h
      · exact ihg h
  | strip _ _ ih =>
      intro hs
      rcases hs.comp_inv with rfl | h | h
      · exact leafTie_comp_of_not_tensor ws (fun _ _ e => nomatch e)
      · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
        trivial
      · rcases h.tensor_inv with rfl | h | h
        · trivial
        · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
          trivial
        · rcases h.tensor_inv with rfl | h | h
          · trivial
          · exact ih h
          · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
            trivial
  | leaf _ =>
      intro hs
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | decLeaf _ ht =>
      intro hs
      rcases hs.comp_inv with rfl | h | h
      · exact ht
      · refine leafTie_of_compTableFree ?_ h
        simp [CompTableFree, decoderExpr]
      · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
        trivial

variable {closeL : ℕ → Bool}

/-- **Every node of an island core with tied leg words has tied leg words.** -/
theorem leafTie_of_islandCoreCT {J s : CExpr S} (hJ : IslandCoreCT closeL localL stripL leafL ws J)
    (hs : COccurs s J) : LeafTie ws s := by
  match J, hJ, hs with
  | .comp (.table l a b) U, hJ, hs =>
      rcases hs.comp_inv with rfl | h | h
      · exact leafTie_comp_of_not_tensor ws (fun _ _ e => nomatch e)
      · rw [h.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
        trivial
      · exact leafTie_of_enlargedCT_occurs hJ.2 h

/-- **The island cores of an expression are island cores with tied leg words.** -/
def CExpr.IslandsCT (closeL localL stripL leafL : ℕ → Bool) (ws : WordProgram) (c : CExpr S) : Prop :=
  ∀ J, COccurs J c → isIslandC closeL J = true → IslandCoreCT closeL localL stripL leafL ws J

/-- **Every leaf of an expression has tied leg words** (Lemma 14.37) when its island cores have tied leg words and,
outside them, no table carries a leaf label: an enlarged decoder leaf ends in a table of a leaf label, so it lies in
an island core. -/
theorem leafTies_of_islandsCT {coreL : ℕ → Bool} (hlc : ∀ l, leafL l = true → coreL l = true) :
    ∀ (c : CExpr S), CExpr.IslandsCT closeL localL stripL leafL ws c →
      CExpr.CoreTablesIn coreL (isIslandC closeL) c → ∀ s, COccurs s c → isLeafC leafL s = true → LeafTie ws s
  | .comp f g, hI, hT, s, hs, hl => by
      by_cases hi : isIslandC closeL (.comp f g) = true
      · exact leafTie_of_islandCoreCT (hI _ .refl hi) hs
      · have hi' : isIslandC closeL (.comp f g) = false := by simpa using hi
        have hf := hT.comp_left hi'
        have hg := hT.comp_right hi'
        rcases hs.comp_inv with rfl | h | h
        · rcases isLeafC_cases hl with ⟨l, a, b, he, -⟩ |
            ⟨w₀, ds, ds', i, e, w₁, a, b, r, ls₁, ls₂, k, l, he, hl'⟩
          · cases he
          · cases he
            have h0 := hg.table
            rw [hlc l hl'] at h0
            cases h0
        · exact leafTies_of_islandsCT hlc f (fun J hJ => hI J (.compL hJ)) hf s h hl
        · exact leafTies_of_islandsCT hlc g (fun J hJ => hI J (.compR hJ)) hg s h hl
  | .tensor f g, hI, hT, s, hs, hl => by
      rcases hs.tensor_inv with rfl | h | h
      · simp [isLeafC] at hl
      · exact leafTies_of_islandsCT hlc f (fun J hJ => hI J (.tens_l hJ)) hT.tensor_left s h hl
      · exact leafTies_of_islandsCT hlc g (fun J hJ => hI J (.tens_r hJ)) hT.tensor_right s h hl
  | .table _ _ _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .identity _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .cup _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .cap _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .occ _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .read _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial
  | .select _, _, _, s, hs, _ => by
      rw [hs.eq_of_atom (fun _ _ e => nomatch e) (fun _ _ e => nomatch e)]
      trivial

/-- **Every leaf of an expression reached from its root has tied leg words** (`leafTies_of_islandsCT`), the nodes
reached from the root being nodes of the expression. -/
theorem leafTies_subAt {coreL : ℕ → Bool} (hlc : ∀ l, leafL l = true → coreL l = true) {c : CExpr S}
    (hI : CExpr.IslandsCT closeL localL stripL leafL ws c) (hT : CExpr.CoreTablesIn coreL (isIslandC closeL) c) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie ws s :=
  fun s _ _ hs hl => leafTies_of_islandsCT hlc c hI hT s (cOccurs_of_subAt hs) hl

end Cores

section Text

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]
  (closeL localL stripL leafL : ℕ → Bool)

end Text

end SymPlGH.Record.Direct
