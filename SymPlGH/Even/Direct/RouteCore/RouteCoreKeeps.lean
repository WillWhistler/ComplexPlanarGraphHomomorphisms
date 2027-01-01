module

public import SymPlGH.Even.Direct.Route.RouteLeafKeeps
public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Evaluation.Odd.Record.LiftedSummedRules
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The selected parts kept at the island cores of the route at the lifts

Lemmas 14.36 and 14.37 (inside an island the enlarged recursion keeps every coordinate in both physical rails, the
rails are never selected at a block, and one pair of rails serves the whole tree), Lemmas 13.27 and 14.34, read at
the lifts of the letters (Section 14: an island core is read at the lifts, its decoder leaves sitting in a tensor
product with a nontrivial twist).

An island core is the closure coupon followed by the enlarged root (`IslandCoreCK`), the enlarged recursion of
Lemma 14.37: local maps, binary tensor products, strips on the subdivisions and leaf coupons, or a decoder of a field
beside the identities of its legs, followed by a leaf coupon (`EnlargedCK`, the identity and the cap of a leg at two
ports, as after a respelling). Its expansion keeps the selected parts off
the summed letters at every lift (`keepsSelSL_islandCore`) by the rules at the lifts, which hold at every twist: a
composite of two such nodes, the second carrying the positions off the summed letters, keeps them
(`keepsSelSL_comp`); a composite whose second node fixes its output positions off the summed letters keeps them
whatever its first node (`keepsSelSL_comp_const`), which reads a decoder: its readers on its input, the occurrence, and
the readers on its outputs beside the identity of its leg, a summed letter, fix the output positions; a tensor product
of such nodes keeps them (`keepsSelSL_tensor`). The table entries keep them through their typed images
(`keepsSelSL_of_typed`), the identities, readers and caps directly. On an output word off the summed letters the core
then keeps the selected parts (`keepsSelL_of_keepsSelSL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Nodes fixing their output positions and nodes keeping the selected parts off the summed letters -/

section Shapes

variable {n : ℕ} {S : CouponSignature n} (sm : Fin n → Bool) (lo : Letter → Fin n) (ws : WordProgram)

/-- **A node fixing its output positions off the summed letters whatever its input**: a composite whose second node
does, a tensor product of such nodes, a reader, a layer of readers, and the identity of a word of summed letters. -/
def RouteFixedC : CExpr S → Prop
  | .comp _ g => RouteFixedC g
  | .tensor f g => RouteFixedC f ∧ RouteFixedC g
  | .select _ => True
  | .read _ => True
  | .identity q => ∀ a ∈ portWordAt ws q, sm (lo a) = true
  | _ => False

/-- **A node keeping the selected parts off the summed letters, from the keeping of its leaves** (`LK`): a composite
whose two nodes keep them, or whose second node keeps them and fixes its output positions; a tensor product of nodes
keeping them; a leaf satisfying `LK`. -/
def RouteKeepsC (LK : CExpr S → Prop) : CExpr S → Prop
  | .comp f g => (RouteKeepsC LK f ∧ RouteKeepsC LK g) ∨ (RouteFixedC sm lo ws g ∧ RouteKeepsC LK g)
  | .tensor f g => RouteKeepsC LK f ∧ RouteKeepsC LK g
  | c => LK c

end Shapes

section Rules

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  (couponLetters : ∀ ρ k g (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
    (couponOutL ρ k g tu).letters = R₀.signature.output k)
  {lo : Letter → Fin R₀.letters} {hdual : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))} {ws : WordProgram}

include couponLetters in
/-- **A composite whose second node fixes its output positions off the summed letters fixes them** at lifts. -/
theorem flowConstSL_comp {u v w : List (Fin R₀.letters)} (f : OExpr R₀.signature u v) {g : OExpr R₀.signature v w}
    (hg : T.FlowConstSL laws sm hreaders couponOutL mat A act g) :
    T.FlowConstSL laws sm hreaders couponOutL mat A act (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) :=
  fun ρ ℓ hc tu tu' h h' => hg ρ ℓ.2.2 hc.2.1 _ _
    (T.letters_outSelL (hreaders := hreaders) couponLetters ρ f ℓ.2.1 tu h)
    (T.letters_outSelL (hreaders := hreaders) couponLetters ρ f ℓ.2.1 tu' h')

include couponLetters in
/-- **The expansion of a node fixing its output positions off the summed letters fixes them at lifts**, over the
expansion with unread rail caps. -/
theorem flowConstSL_of_routeFixedC : ∀ (c : CExpr R₀.signature), RouteFixedC sm lo ws c →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps) →
        T.FlowConstSL laws sm hreaders couponOutL mat A act E.2.2
  | .select ls, _, _, _, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact T.flowConstSL_of_isReads couponLetters (readsOn ls) (isReads_readsOn ls)
  | .read a, _, _, _, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact T.flowConstSL_of_isReads couponLetters (Expr.read (S := R₀.signature) a) trivial
  | .identity _, hq, _, _, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      refine T.flowConstSL_id_summed (laws := laws) (hreaders := hreaders) (couponOutL := couponOutL) (mat := mat)
        (A := A) (act := act) fun a ha => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hq x hx
  | .comp _ g, hq, _, _, hE => by
      obtain ⟨_, _, _, e, _, _, _, -, hg, rfl, -⟩ := expandVars_comp_inv hE
      exact flowConstSL_comp T sm hreaders couponOutL couponLetters e (flowConstSL_of_routeFixedC g hq hg)
  | .tensor f g, hq, _, _, hE => by
      obtain ⟨_, _, _, _, _, _, _, _, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      exact T.flowConstSL_tensor couponLetters (flowConstSL_of_routeFixedC f hq.1 hf)
        (flowConstSL_of_routeFixedC g hq.2 hg)
  | .occ _, hq, _, _, _ => hq.elim
  | .table _ _ _, hq, _, _, _ => hq.elim
  | .cup _, hq, _, _, _ => hq.elim
  | .cap _, hq, _, _, _ => hq.elim

variable (hA : TwistLaws RT A act) (hk : LiftedLetters.CouponFlowSL sm couponOutL)

include couponLetters hA hk in
/-- **The expansion of a node keeping the selected parts off the summed letters from its leaves keeps them at
lifts** (Lemma 14.37 at the lifts; `keepsSelSL_comp`, `keepsSelSL_comp_const`, `keepsSelSL_tensor`), when every
coupon carries the positions off the summed letters (`hk`) and the expansions of the leaves satisfying `LK` keep
them (`hleaf`). -/
theorem keepsSelSL_of_routeKeepsC (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    {LK : CExpr R₀.signature → Prop}
    (hleaf : ∀ c : CExpr R₀.signature, IsLeafC c → LK c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps) →
        T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2) :
    ∀ (c : CExpr R₀.signature), RouteKeepsC sm lo ws LK c →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps) →
        T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2
  | .comp f g, hq, _, _, hE => by
      obtain ⟨_, _, _, e, e', _, _, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      rcases hq with ⟨hqf, hqg⟩ | ⟨hfx, hqg⟩
      · exact T.keepsSelSL_comp couponLetters hA (keepsSelSL_of_routeKeepsC hT hR hleaf f hqf hf)
          (keepsSelSL_of_routeKeepsC hT hR hleaf g hqg hg) (T.flowRespSL_of_coupons couponLetters hk e')
      · exact T.keepsSelSL_comp_const couponLetters hA e (keepsSelSL_of_routeKeepsC hT hR hleaf g hqg hg)
          (flowConstSL_of_routeFixedC T sm hreaders couponOutL couponLetters g hfx hg)
  | .tensor f g, hq, _, _, hE => by
      obtain ⟨_, _, _, _, _, _, _, _, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      exact T.keepsSelSL_tensor couponLetters hA hT hR (keepsSelSL_of_routeKeepsC hT hR hleaf f hq.1 hf)
        (keepsSelSL_of_routeKeepsC hT hR hleaf g hq.2 hg)
  | .occ k, hq, _, _, hE => hleaf (.occ k) trivial hq hE
  | .read a, hq, _, _, hE => hleaf (.read a) trivial hq hE
  | .select ls, hq, _, _, hE => hleaf (.select ls) trivial hq hE
  | .table l s t, hq, _, _, hE => hleaf (.table l s t) trivial hq hE
  | .identity q, hq, _, _, hE => hleaf (.identity q) trivial hq hE
  | .cup q, hq, _, _, hE => hleaf (.cup q) trivial hq hE
  | .cap q, hq, _, _, hE => hleaf (.cap q) trivial hq hE

end Rules

/-! ## The island cores -/

section Cores

variable {n : ℕ} {S : CouponSignature n} (sm : Fin n → Bool) (lo : Letter → Fin n) (ws : WordProgram)
  (closeL localL stripL leafL : ℕ → Bool)

/-- **The leaves of an island core other than its occurrences**: the nodes read by a handle that are not
occurrences. -/
def CoreLeafK : CExpr S → Prop := fun c => IsLeafC c ∧ ∀ k, c ≠ .occ k

/-- **An enlarged root keeps the selected parts off the summed letters from the keeping of its leaves other than its
occurrences** (Lemma 14.37): a local map followed by its child, a tensor product, a strip on the identities of its
legs beside its child, a leaf coupon, and a decoder of a field beside the identities of its legs followed by a leaf
coupon, the decoder fixing its output positions off the summed letters by its readers and the identity of its summed
leg. -/
theorem routeKeepsC_of_enlarged {U : CExpr S} (hU : EnlargedCK localL stripL leafL U) :
    EnlargedLegsC sm lo ws U → RouteKeepsC sm lo ws (CoreLeafK (S := S)) U := by
  induction hU with
  | node _ _ ih => exact fun hlg => Or.inl ⟨⟨trivial, fun _ h => nomatch h⟩, ih hlg⟩
  | tensor _ _ ihf ihg => exact fun hlg => ⟨ihf hlg.1, ihg hlg.2⟩
  | strip _ _ ih => exact fun hlg => Or.inl ⟨⟨trivial, fun _ h => nomatch h⟩, ⟨trivial, fun _ h => nomatch h⟩,
      ih hlg.2.1, ⟨trivial, fun _ h => nomatch h⟩⟩
  | leaf _ => exact fun _ => ⟨trivial, fun _ h => nomatch h⟩
  | @decLeaf k r l w₀ w₁ ds ds' i e s t _ =>
      intro hlg
      have hq : ∀ a ∈ portWordAt ws (r, false), sm (lo a) = true := hlg
      have hG : RouteFixedC sm lo ws (S := S) (.tensor (.select (S.output k).dropLast) (.identity (r, false))) :=
        ⟨trivial, hq⟩
      have hGk : RouteKeepsC sm lo ws (CoreLeafK (S := S))
          (.tensor (.select (S.output k).dropLast) (.identity (r, false))) :=
        ⟨⟨trivial, fun _ h => nomatch h⟩, ⟨trivial, fun _ h => nomatch h⟩⟩
      have hOcc : RouteKeepsC sm lo ws (CoreLeafK (S := S))
          (.comp (.occ k) (.tensor (.select (S.output k).dropLast) (.identity (r, false)))) :=
        Or.inr ⟨hG, hGk⟩
      have hD : RouteKeepsC sm lo ws (CoreLeafK (S := S)) (decoderExpr k r) := by
        unfold decoderExpr
        exact Or.inr ⟨hG, hOcc⟩
      have hY : RouteKeepsC sm lo ws (CoreLeafK (S := S))
          (.comp (.tensor (decoderExpr k r) (.identity ds))
            (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) :=
        Or.inl ⟨⟨hD, ⟨trivial, fun _ h => nomatch h⟩⟩, ⟨⟨trivial, fun _ h => nomatch h⟩,
          ⟨⟨trivial, fun _ h => nomatch h⟩, ⟨trivial, fun _ h => nomatch h⟩⟩⟩⟩
      exact Or.inl ⟨⟨⟨trivial, fun _ h => nomatch h⟩, ⟨hY, ⟨trivial, fun _ h => nomatch h⟩⟩⟩,
        ⟨trivial, fun _ h => nomatch h⟩⟩

/-- **An island core keeps the selected parts off the summed letters from the keeping of its leaves other than its
occurrences** (Lemma 14.37): the closure coupon followed by the enlarged root. -/
theorem routeKeepsC_of_islandCore {c : CExpr S} (hc : IslandCoreCK closeL localL stripL leafL c)
    (hlg : EnlargedLegsC sm lo ws c) : RouteKeepsC sm lo ws (CoreLeafK (S := S)) c := by
  cases c with
  | comp f U =>
      cases f with
      | table l s t =>
          exact Or.inl ⟨⟨trivial, fun _ h => nomatch h⟩, routeKeepsC_of_enlarged sm lo ws localL stripL leafL hc.2 hlg⟩
      | _ => exact hc.elim
  | _ => exact hc.elim

end Cores

/-! ## The selected parts kept at an island core -/

section CoreKeeps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (A : H → Matrix RT.Reg RT.Reg L.K) (hA1 : A 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  {lo : Letter → Fin R₀.letters} {hdual : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))} {ws : WordProgram}

include hsm hA1 hact hco couponLettersL in
/-- **An island core keeps the selected parts at the lifts on an output word off the summed letters**
(Lemmas 14.36 and 14.37 at the lifts): its expansion keeps them off the summed letters by the rules at the lifts
from its leaves, the table entries and the cups through their typed images (`liftWordKeeps`, from the typed entries
keeping them off the summed letters, `hXK`, `hcupK`), the identities, readers, layers of readers and caps directly,
every coupon carrying the positions off the summed letters (`hk`) and the legs of its decoders summed (`hlg`); on an
output word off the summed letters it keeps them (`keepsSelL_of_keepsSelSL`). -/
theorem keepsSelL_islandCore (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hXU : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → Expr.Untwisted T.σ e)
    (hXK : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → ∀ ρ h,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hcupK : ∀ W e, (datumExpansionAt lo hdual rail table).cup W = some e → ∃ h : Expr.Untwisted T.σ e, ∀ ρ,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hk : LiftedLetters.CouponFlowSL sm couponOutL) (closeL localL stripL leafL : ℕ → Bool) {c : CExpr R₀.signature}
    (hc : IslandCoreCK closeL localL stripL leafL c) (hlg : EnlargedLegsC sm lo ws c)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps))
    (hout : ∀ a ∈ E.2.1, sm a = false) :
    T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act E.2.2 := by
  apply keepsSelL_of_keepsSelSL T sm smT hsm hout
  refine keepsSelSL_of_routeKeepsC T sm hreaders couponOutL couponLettersL hA hk hT hR ?_ c
    (routeKeepsC_of_islandCore sm lo ws closeL localL stripL leafL hc hlg) hE
  intro c' hc' hLK E' ps' hE'
  by_cases hw : IsWordNode c'
  · exact T.liftWordKeeps sm smT hsm I laws hreaders A hA1 act hact couponOutT couponOutL hco couponLettersL _ ws
      hXU hXK hcupK c' hw hE'
  · cases c' with
    | read a =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE'
        obtain ⟨rfl, -⟩ := hE'
        exact T.keepsSelSL_of_keepsSelL fun ρ ℓ tu htu hcn => T.selAllL_reads couponLettersL hA hT hR ρ
          (Expr.read (S := R₀.signature) a) trivial ℓ hcn tu htu tu.pos
    | select ls =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE'
        obtain ⟨rfl, -⟩ := hE'
        exact T.keepsSelSL_of_keepsSelL
          (keepsSelL_readsOn T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR ls)
    | occ k => exact absurd rfl (hLK.2 k)
    | comp _ _ => exact hc'.elim
    | tensor _ _ => exact hc'.elim
    | table _ _ _ => exact absurd trivial hw
    | identity _ => exact absurd trivial hw
    | cup _ => exact absurd trivial hw
    | cap _ => exact absurd trivial hw

end CoreKeeps

end SymPlGH.Record.Direct
