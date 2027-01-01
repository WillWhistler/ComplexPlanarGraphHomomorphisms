module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWordOK

/-!
# The blocks of the walk read the evaluator: the table entries

Lemma 14.37. A fold of the letter
transports has no reader slot (`kfTurns_tr`); the new current of a transport node is read by a program of the
transports (`htrB` of `walkLeaves_ok`). A table entry of kind F is read in the fixed table at its short port words, the
prefix of its oracle value and its input; the prefix of `KT + 1` slots decides its entry when the reader slots of the
listed entries are at most `KT` (`kfVal_take`, `kfOut_take`, `kfBlock_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken DecoProgram eraseDecorated readsOn readsSlots Word
  Letter OExpr Forced dualLetter portWordAt trW transportFold transportLeaf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The transports have no reader slot -/

section Turns

variable {n : ℕ} {S : CouponSignature n}

/-- A coupon cast along its input and output words has no reader slots. -/
theorem readSlots_coupon_cast {u v : List (Fin n)} (k : Fin S.coupons) (h1 : S.input k = u) (h2 : S.output k = v) :
    readSlots (h2 ▸ h1 ▸ Expr.coupon (S := S) k : Expr S u v) = [] := by
  subst h1
  subst h2
  rfl

variable (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- A transport leaf has no reader slots. -/
theorem readSlots_transportLeaf (x : Letter) (N : ℕ) : readSlots (transportLeaf lo cl tr tp tin tout x N) = [] :=
  readSlots_coupon_cast (tp x N) (tin x N) (tout x N)

/-- A transport fold has no reader slots. -/
theorem readSlots_transportFold : ∀ (Y : Word) (N : ℕ), readSlots (transportFold lo cl tr tp tin tout Y N) = []
  | [], _ => rfl
  | x :: Y, N => by
      simp only [transportFold, readSlots, readSlots_transportFold Y N, readSlots_transportLeaf]
      rfl

end Turns

/-! ## The table entries -/

section Tables

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (trLabel : ℕ)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (isStrip : ℕ → Bool) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel R R.Perms) (LB : LedgerOps Λ) (Gl : List ℕ) (K : ℕ)
  (env : WEnv T Gl d) (y : List (Fin d)) (c : CExpr R.signature) (lens : List ℕ) (vals : List R.Perms) (Ks : ℕ)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))

variable {code hr couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
  toutS isStrip Pt Rd gateE idE Or Ir LB Gl K env y c lens vals Ks}

/-- **A prefix of the slots decides the entry of a table entry** when its reader slots are fewer. -/
theorem kfVal_take {l : ℕ} {u v : Word} {KT : ℕ}
    (hKT : ∀ e, X.table l u v = some e → (readSlots e).length ≤ KT) (τ : List (Fin d)) (h : R.Perms) (su : SelWord R)
    (col : Fin M.blocks) :
    kfVal laws X T couponOut carries leaf l u v (τ.take (KT + 1)) h su col =
      kfVal laws X T couponOut carries leaf l u v τ h su col := by
  unfold kfVal
  rcases hX : X.table l u v with _ | e
  · rfl
  · by_cases hτ : τ.length ≤ KT + 1
    · rw [List.take_of_length_le hτ]
    · have hk := hKT e hX
      have h1 : (τ.take (KT + 1)).length ≠ (readSlots e).length := by rw [List.length_take]; omega
      have h2 : τ.length ≠ (readSlots e).length := by omega
      simp only [slotLabels_none_of_length e _ h1, slotLabels_none_of_length e _ h2]

/-- The output of a table entry depends only on the first `KT + 1` entries of the tuple when every expression of the
entry has at most `KT` reader slots. -/
theorem kfOut_take {l : ℕ} {u v : Word} {KT : ℕ}
    (hKT : ∀ e, X.table l u v = some e → (readSlots e).length ≤ KT) (τ : List (Fin d)) (su : SelWord R) :
    kfOut laws X couponOut l u v (τ.take (KT + 1)) su = kfOut laws X couponOut l u v τ su := by
  unfold kfOut
  rcases hX : X.table l u v with _ | e
  · rfl
  · by_cases hτ : τ.length ≤ KT + 1
    · rw [List.take_of_length_le hτ]
    · have hk := hKT e hX
      have h1 : (τ.take (KT + 1)).length ≠ (readSlots e).length := by rw [List.length_take]; omega
      have h2 : τ.length ≠ (readSlots e).length := by omega
      simp only [slotLabels_none_of_length e _ h1, slotLabels_none_of_length e _ h2]

/-- **A table entry without expansion** has no entry, its moved input as output and one word node. -/
theorem resM_table_none {l : ℕ} (hl : l ≠ trLabel) (hst : isStrip l = false) {s t : ℕ × Bool}
    (hX : X.table l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) = none) (v off : ℕ)
    (h : R.Perms) (σ : DecoSel R R.Perms) :
    resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (CExpr.table l s t) v off h σ =
      (noneCol T, σ.tokens.map (moveTok h), 1) := by
  unfold resM resF
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext col
    simp only [evalOI]
    rw [memoHO_kf hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
      toutS isStrip Pt Rd gateE idE Or Ir l hl hst s t off h σ col]
    unfold kfVal
    rw [hX]
    rfl
  · simp only [outO]
    rw [show memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (CExpr.table l s t) off
        ((decoAlg P D).move h σ) = (match kfOut laws X couponOut l (portWordAt (eraseDecorated P) s)
          (portWordAt (eraseDecorated P) t) (selTurns hr (DecoSel.den P D (Or off)))
          (DecoSel.den P D (DecoSel.move h σ)) with
          | some w => DecoSel.lit w
          | none => DecoSel.move h σ) from
      memoHout_kf hr couponOut X cl tr P D trLabel rr isStrip Or l hl hst s t off (DecoSel.move h σ)]
    unfold kfOut
    rw [hX]
    exact tokens_move h σ
  · rfl

/-- **The block at a table entry of kind F reads the memoised handle.** -/
theorem kfBlock_ok (hB : EnvBase T Gl code y c P D lens vals Ks env)
    (hE : EnvTabs couponOut X cl tr tp tin tout P D letterCup letterCap hF T carries leaf letterH rr kc tinS toutS Or Ir
      Gl K env)
    (KFE : List (ℕ × Word × Word)) (KT : ℕ) {l : ℕ} (hl : l ≠ trLabel) (hst : isStrip l = false)
    (hKFE : ∀ u v e, X.table l u v = some e → (l, u, v) ∈ KFE)
    (hKFEK : ∀ e ∈ KFE, e.2.1.length ≤ K ∧ e.2.2.length ≤ K)
    (hKT : ∀ u v e, X.table l u v = some e → (readSlots e).length ≤ KT)
    {s t : ℕ × Bool} {q v : ℕ} (hs : SubAt c 0 0 (CExpr.table (S := R.signature) l s t) q v) (kind off : ℕ)
    (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) (hOr : NoDupRef (Or off))
    (hlen : DecoSel.len P σ = P.len s.1) :
    (kfBlockProgram (laws := laws) T LB Gl hr couponOut carries leaf X KFE KT K).run
        (env, (kind, rootAt q (CExpr.table (S := R.signature) l s t), v, off, h, σ.tokens)) =
      resM code hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir y isIslandC islandH (CExpr.table l s t) v off h σ := by
  have ht : tokAt env.1.1.1 (rootAt q (CExpr.table (S := R.signature) l s t)) = (2, l, s, t) := by
    rw [hB.toks, tokAt_root_eq hs]; rfl
  have hpw : (portWordAt (eraseDecorated P) s).length = P.len s.1 := length_pw_erase (P := P) s.1 s.2
  have hden : DecoSel.len P σ = (portWordAt (eraseDecorated P) s).length := by rw [hpw, hlen]
  rw [kfBlockProgram_run]
  dsimp only
  rw [ht]
  dsimp only
  rw [hE.wins, SymPlGH.Record.Direct.CompileProg.portBW_eq, SymPlGH.Record.Direct.CompileProg.portBW_eq]
  by_cases hshort : (portWordAt (eraseDecorated P) s).length ≤ K ∧ (portWordAt (eraseDecorated P) t).length ≤ K
  · obtain ⟨hu, hv⟩ := hshort
    simp only [hu, hv, ↓reduceIte]
    have hkey : kfKeyF T Gl hr KT (env, (kind, rootAt q (CExpr.table (S := R.signature) l s t), v, off, h, σ.tokens))
        (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) =
        (l, portWordAt (eraseDecorated P) s, portWordAt (eraseDecorated P) t,
          (selTurns hr (DecoSel.den P D (Or off))).take (KT + 1), h, DecoSel.den P D σ) := by
      unfold kfKeyF
      dsimp only
      rw [ht, hE.turns, denPrefix_env hB (Or off) hOr, denPrefix_env hB σ hσ, den_full P D σ hden]
      simp [selTurns, List.map_take]
    have hsu : (DecoSel.den P D σ).length ≤ K := by rw [← DecoSel.len_eq P D σ, hden]; exact hu
    rw [hkey, kfTabProgram_run (laws := laws) T LB couponOut carries leaf X KFE (KT + 1) K l _ _ (hKFE _ _) _
      (by simp) h _ hsu]
    unfold kfV resM resF
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext col
      simp only [evalOI]
      rw [memoHO_kf hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir l hl hst s t off h σ col]
      exact kfVal_take (hKT _ _) _ h _ col
    · simp only [outO]
      rw [show memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (CExpr.table l s t) off
          ((decoAlg P D).move h σ) = (match kfOut laws X couponOut l (portWordAt (eraseDecorated P) s)
            (portWordAt (eraseDecorated P) t) (selTurns hr (DecoSel.den P D (Or off)))
            (DecoSel.den P D (DecoSel.move h σ)) with
            | some w => DecoSel.lit w
            | none => DecoSel.move h σ) from
        memoHout_kf hr couponOut X cl tr P D trLabel rr isStrip Or l hl hst s t off (DecoSel.move h σ),
        kfOut_take (hKT _ _), DecoSel.den_move]
      rcases kfOut laws X couponOut l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t)
        (selTurns hr (DecoSel.den P D (Or off))) (SelWord.move h (DecoSel.den P D σ)) with _ | w
      · exact (tokens_move h σ).symm
      · rfl
    · rfl
  · have hX : X.table l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) = none := by
      rcases hx : X.table l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t) with _ | e
      · rfl
      · exact absurd (hKFEK _ (hKFE _ _ e hx)) hshort
    rw [resM_table_none isIslandC islandH hl hst hX]
    by_cases hu : (portWordAt (eraseDecorated P) s).length ≤ K <;>
      by_cases hv : (portWordAt (eraseDecorated P) t).length ≤ K
    · exact absurd ⟨hu, hv⟩ hshort
    all_goals simp only [hu, hv, ↓reduceIte]

end Tables

end SymPlGH.Evaluation.Odd.Record.EvenProg
