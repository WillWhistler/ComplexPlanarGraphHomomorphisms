module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWalkR
public import SymPlGH.Even.Direct.TD.TDCoreOutputs

/-!
# The outputs of the table entries of the walk at the relift

Lemma 14.37, at the lifts of the letters (Lemma 14.24).

At the relift the output-only walk reads a table entry of an island core on the input of the frame retyped at the
right lift of its state (`rtFrProgram`), by the dispatch of the table entries (`tabOPK`), and retypes the output at that
lift (`rtAToksProgram`). Where the dispatch computes the outputs of the table entries on the retyped inputs
(`tabOPK_tabO`), the walk outputs the retyped output of the handle at the lifts of the nodes (`tdHoutLR`), which is
the output of the retyping output handle at the table entry (`tabO_relift`: the hypothesis `htabO` of the walk at
the relift).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits NoDupRef
  SubAt yseg)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
      (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
      (.ref a m b))).map untyped) (refLift T untyped (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount vals P act κ) a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a))

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
local notation "AL" => liftSelTyped T readers hreaders untyped hun act PT DT hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

set_option quotPrecheck false in
/-- The input of a frame retyped at the right lift of its state. -/
local notation "RT1" ρ:max τ:max => rtR T readers hreaders untyped hun act PT DT hunlo hS hcons lo P ρ τ

include hlo hdual hmate in
/-- **The walk at the relift outputs the retyped output of the handle at the lifts of the nodes at the table entries of
the island cores** (Lemmas 14.24 and 14.37; the hypothesis `htabO` of the walk at the relift): on the
frame with its input retyped (`rtFrProgram_encTyped`), the dispatch computes the output of the handle with the strips on
their oracle values on the retyped input (`tabOPK_tabO`), which is the handle at the lifts of the nodes, and the walk
retypes it at the right lift (`rtAToks_encTyped`). The conditions on the dispatch are asked on the retyped inputs of
the frames where the condition `C'` holds. -/
theorem tabO_relift (hact1 : ∀ g, act 1 g = g) (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, NoDupRef (Or off)) (inProgram outP : CExpr R₀.signature → H) (stripLP : Program ℕ Bool NB BB)
    (hstripLP : ∀ l, stripLP.run l = stripL l)
    (stripOP kfOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) (c : CExpr R₀.signature)
    (e : EL) (hc : e.1.1.1 = c.tokens) (htab : TabReads T untyped PT DT e.2.1.2) {vals' : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (PT, CompileProg.lensOf PT, vals')) (y : List (Fin d))
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Prop)
    (hnt : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → l ≠ trLabel)
    (hstripO : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = true →
        stripOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T untyped e.2.1.2 (RT1 ρ τ).1)) =
          encTyped T untyped e.2.1.2 (kfOutST laws T PT DT I lo₀ table₀ couponOut l (portWordAt ws a)
            (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) (RT1 ρ τ).1))
    (hkfO : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = false →
        kfOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T untyped e.2.1.2 (RT1 ρ τ).1)) =
          encTyped T untyped e.2.1.2 (kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws a)
            (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off))) (RT1 ρ τ).1)) :
    ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        (rtAToksProgram T readers hreaders untyped hun act).run ((ρ, e.2.2.1.1.1.2.1),
          ((tabOPK Tb LB Gl R₀ d T untyped clP s₀ trLabel stripLP stripOP kfOP).comp
            (rtFrProgram Tb LB Gl R₀ d T readers hreaders untyped hun act)).run
            (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
              encTyped T untyped e.2.1.2 τ.1))) =
          encTyped T untyped e.2.1.2 (RT1 ρ
            (tdHoutLR laws T readers hreaders untyped hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
              trLabel hr couponOutL code lo P stripL Or Ir (.table l a b)
              (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ)).1 := by
  intro l a b q v hs off ρ t τ hC
  rw [Program.comp_run, rtFrProgram_encTyped Tb LB Gl lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS hcons
    hact1 e htab hctx 5 _ v off (ρ, 1, t) τ]
  have key := tabOPK_tabO Tb LB Gl d T readers hreaders untyped hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
    cl tr trLabel hr couponOutL code clP s₀ stripL Or Ir hO inProgram outP stripLP hstripLP stripOP kfOP c e hc y
    (fun s y' off' ρ' τ' => ∃ τ₀, C' s y' off' ρ' τ₀ ∧ τ' = RT1 ρ' τ₀)
    (fun l a b q v hs off ρ τ' h => by
      obtain ⟨τ₀, h₀, -⟩ := h
      exact hnt l a b q v hs off ρ τ₀ h₀)
    (fun l a b q v hs off ρ t τ' h hst => by
      obtain ⟨τ₀, h₀, rfl⟩ := h
      exact hstripO l a b q v hs off ρ t τ₀ h₀ hst)
    (fun l a b q v hs off ρ t τ' h hst => by
      obtain ⟨τ₀, h₀, rfl⟩ := h
      exact hkfO l a b q v hs off ρ t τ₀ h₀ hst)
    l a b q v hs off ρ t (RT1 ρ τ) ⟨τ, hC, rfl⟩
  erw [key, rtAToksProgram_run, rtAToks_encTyped lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS hcons
    hact1 htab (fun a => by rw [hctx]; exact CompileProg.lensOf_getD _ a) ρ]
  rfl

end Relift

end SymPlGH.Record.Direct
