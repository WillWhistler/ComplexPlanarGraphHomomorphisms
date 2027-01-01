module

public import SymPlGH.Decision.Even.Exist.CertFrameBank
public import SymPlGH.Decision.Even.Exist.CertFrameEnt
public import SymPlGH.Decision.Even.Exist.CouponLaws

/-!
# The coupons of an even certificate at its frame

Theorem 42.1, Section 42 and Section 14, at the frame of the
certificate. Every coupon of the frame (the junctions, the vertex coupons and the edge coupon) holds an owner of the
replay table in normal form: its column holds the owner (`nfColM`), its one term holds the map of the owner in its map
slot (`nfJM`), with the vacua of the currents of the vacuum factors of the owner (`termIdx`, `term_eq`). The decoder
of a vertex coupon holds the field decoder of its normalized state (`vdecM`). At every assignment agreeing with these
slots the coupons are filled (`cpnFill_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace CertFrame

/-! ### The terms of the owners -/

section Terms

variable (St Cat) (F : CertFrame) (vi : ∀ s, TableBank DL DR s → ℕ)

/-- The current of a vacuum factor of an owner: the flagged current of the bank letter of its vacuum. -/
def kIdx (ws : WordProgram) (s : Bool) (e : Expr) : Option ℕ :=
  match factorKind (E := E) St Cat ws s e with
  | some (some M) => some (vi s M)
  | _ => none

/-- **The term of an owner in the frame**: the currents of its two vacuum factors. -/
def termIdx (ws : WordProgram) (r : Expr) : FTerm :=
  (kIdx (E := E) St Cat vi ws true (nfParts r).1, kIdx (E := E) St Cat vi ws false (nfParts r).2.1)

variable {St Cat F vi}

/-- The vacuum reference of a factor index is the factor vacuum. -/
theorem vref_kIdx (ws : WordProgram) (s : Bool) (e : Expr) :
    F.vref (kIdx (E := E) St Cat vi ws s e) = factorVac (E := E) St Cat (F.vacOfF vi) ws s e := by
  unfold kIdx factorVac
  rcases factorKind (E := E) St Cat ws s e with _ | _ | M
  · rfl
  · rfl
  · rfl

/-- **The term of an owner at the frame is the term of the owner in the certificate.** -/
theorem term_eq (J : SlotName) (ws : WordProgram) (r : Expr) :
    F.term J (termIdx (E := E) St Cat vi ws r) = nfTerm (E := E) St Cat (F.vacOfF vi) ws r (F.pos J) := by
  simp only [term, termIdx, nfTerm, vref_kIdx]

/-- The word of the term of `v` at a slot is the term word of `v`. -/
theorem termWord_term (J : SlotName) (v : FTerm) : termWord (F.term J v) = F.termW v := by
  obtain ⟨v₁, v₂⟩ := v
  cases v₁ <;> cases v₂ <;> rfl

end Terms

/-! ### The matrices of the coupons -/

variable (I FD typing) (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field) (wl : ℕ → Word)
  (F : CertFrame)

/-- **The column slot of a coupon**: its owner, scaled. -/
def nfColM (ws : WordProgram) (r : Expr) (κ : ℂ) (W : Word) : FM := fun a _ =>
  κ * E.K.complexEmbedding (r.eval (I.replayTable FD typing).alphabet ws
    (expandI E.dim wl W (unflat (dimsOf F.dimL W) a))
    [])

/-- **The map slot of a coupon**: the map of its owner with the scales of its factors. -/
def nfJM (ws : WordProgram) (r : Expr) (κ : ℂ) (W : Word) (v : FTerm) : FM := fun a c =>
  nfJ I FD typing ws r κ (expandI E.dim wl W (unflat (dimsOf F.dimL W) a))
    (expandI E.dim wl (F.termW v) (unflat (dimsOf F.dimL (F.termW v)) c))

/-- **The decoder slot of a vertex coupon**: the field decoder of its normalized state. -/
def vdecM (sh : Bool) (nv : ℕ) : FM := fun x e =>
  E.K.complexEmbedding ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
    (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)])
    (unflat (dimsOf E.dim (ent.zword sh nv)) e ++ [x]) [])

/-- **The frame fits the coupons**: the terms of the coupons are the terms of their owners, and every vertex coupon
`n` of a shore holds the normalized state `vnv sh n` of its grade on its letter, scaled by `vμ sh n`, whose scaled
field is the field of the pair of the coupon at the replica colours. -/
structure CpnFit (vi : ∀ s, TableBank DL DR s → ℕ) (vnv : Bool → ℕ → ℕ) (vμ : Bool → ℕ → ℂ) (z : ℂ) (d : CycCode) :
    Prop where
  jn : ∀ sh j, 1 ≤ j → j ≤ F.N → F.jnT sh j = termIdx (E := E) St Cat vi ent.fixedWords (ent.jn sh j)
  edge : F.edgeT = termIdx (E := E) St Cat vi ent.fixedWords ent.edge
  vnTerm : ∀ sh, ∀ n < F.nV sh, (F.vn sh n).2.2.2 = termIdx (E := E) St Cat vi ent.fixedWords (ent.vnode sh (vnv sh n))
  vnState : ∀ sh, ∀ n < F.nV sh, vnv sh n < ent.fieldCount sh ∧ ent.grade sh (vnv sh n) = (F.vn sh n).1
  vnLetter : ∀ sh, ∀ n < F.nV sh, wl (F.vn sh n).2.2.1 = ent.zword sh (vnv sh n)
  vnLink : ∀ sh, ∀ n < F.nV sh, ∀ a < F.q, vμ sh n * E.K.complexEmbedding (E.ι (ent.vconst sh (vnv sh n))) *
    E.K.complexEmbedding (E.ι (field sh (vnv sh n) a)) =
      (replicaPat d.2.2.1 ((shorePairs d sh).getD (F.vn sh n).2.1 (0, [])).2 a).elim 0 fun e => z ^ e

/-- **The matrices of the coupons.** -/
structure CpnMats (M : SlotName → FM) (vnv : Bool → ℕ → ℕ) (vμ : Bool → ℕ → ℂ) : Prop where
  jnCol : ∀ sh j, M (.jnCol sh j) = nfColM I FD typing wl F ent.fixedWords (ent.jn sh j) 1 (F.jnW sh j)
  jnJ : ∀ sh j, M (.jnJ sh j) = nfJM I FD typing wl F ent.fixedWords (ent.jn sh j) 1 (F.jnW sh j) (F.jnT sh j)
  vnCol : ∀ sh n, M (.vnCol sh n) =
    nfColM I FD typing wl F ent.fixedWords (ent.vnode sh (vnv sh n)) (vμ sh n) (F.vnW sh n)
  vnJ : ∀ sh n, M (.vnJ sh n) =
    nfJM I FD typing wl F ent.fixedWords (ent.vnode sh (vnv sh n)) (vμ sh n) (F.vnW sh n) (F.vn sh n).2.2.2
  vdec : ∀ sh n, M (.vdec sh n) = vdecM I FD typing ent sh (vnv sh n)
  edgeJ : M .edgeJ =
    nfJM I FD typing wl F ent.fixedWords ent.edge (E.K.complexEmbedding (E.ι ent.econst))⁻¹ F.edgeW F.edgeT

variable {I FD typing ent wl F} (ex : List (List MTok × List MTok)) {M : SlotName → FM} {M' : ℕ → FM}
  {vi : ∀ s, TableBank DL DR s → ℕ} {d : CycCode}

/-- **A coupon of the frame holds its owner in normal form** at every assignment agreeing with the slots. -/
theorem nfFill_frame {ws : WordProgram} {r : Expr} {P W : Word} {κ : ℂ} {Ccol J : SlotName} {v : FTerm}
    (hW : ∀ a ∈ W, a.1 < F.nL) (hexp : expandW wl W = P) (hv : v = termIdx (E := E) St Cat vi ws r)
    (hCm : Ccol ∈ F.slotNames) (hCs : F.szOf Ccol = (wdim F.roles W, 1))
    (hCol : ∀ a < wdim F.roles W, F.fullM M Ccol a 0 = nfColM I FD typing wl F ws r κ W a 0)
    (hJm : J ∈ F.slotNames) (hJs : F.szOf J = (wdim F.roles W, wdim F.roles (termWord (F.term J v))))
    (hJ : F.fullM M J = nfJM I FD typing wl F ws r κ W v) (hag : F.Agrees ex F.lay M M') :
    NFFill (I := I) (FD := FD) (typing := typing) (F.vacOfF vi) wl (F.parts.shapeWith ex) F.lay F.roles M' ws r P κ
      (W, F.pos Ccol, [F.term J v]) where
  letters := fun a ha => by rw [length_letters]; exact hW a ha
  word := hexp
  slot := by
    refine ⟨F.pos J, by rw [hv, term_eq], fun a ha c hc => ?_⟩
    have hc' : c < (F.szOf J).2 := by
      rw [hJs]
      rw [hv, term_eq]
      exact hc
    rw [F.aug_pos_entry ex hag hJm (by rw [hJs]; exact ha) hc', hJ, nfJM]
    subst hv
    rw [← term_eq, termWord_term, roles_dim]
  col := fun a ha => by
    rw [F.aug_pos_entry ex hag hCm (by rw [hCs]; exact ha) (by rw [hCs]; exact Nat.zero_lt_one), hCol a ha, nfColM,
      roles_dim]

/-- The expanded junction word is the string followed by the duals of the first and predecessor
    strings. -/
theorem expandW_jn (EF : EntFit ent F wl) {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    expandW wl (F.jnW sh j) = ent.str sh j ++ (WordNode.dualWord (ent.str sh 1) ++
      WordNode.dualWord (ent.str sh (predGrade ent.N j))) := by
  have hN : 1 ≤ F.N := by omega
  have hp := predGrade_le (by omega : 0 < F.N) h1 hj
  simp only [jnW, expandW, wholeWord, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [EF.str sh j h1 hj, EF.str sh 1 le_rfl hN, EF.str sh _ hp.1 hp.2, EF.N]

/-- **The coupons are filled** at every assignment agreeing with the slots. -/
theorem cpnFill_frame (FO : F.FrameOK d) (EF : EntFit ent F wl) {z : ℂ} (EM : EntMats ent F M z)
    {vnv : Bool → ℕ → ℕ} {vμ : Bool → ℕ → ℂ} (CF : CpnFit I FD typing ent wl F vi vnv vμ z d)
    (CM : CpnMats I FD typing ent wl F M vnv vμ) (hag : F.Agrees ex F.lay M M') :
    CpnFill I FD typing ent (F.vacOfF vi) wl F.xs (F.parts.shapeWith ex) F.lay F.roles F.entRoles F.cpnRoles M' d where
  jnsLen := fun sh => by rw [cpn_jns]; simp [lay_N]
  jn := by
    intro sh j h1 hj
    rw [lay_N] at hj
    have hp := predGrade_le FO.N_pos h1 hj
    rw [F.cpn_jn h1 hj]
    refine ⟨by rw [lay_N]; rfl, ?_⟩
    have hm := mem_strs (F := F) (sh := sh) h1 hj
    refine nfFill_frame ex (Ccol := .jnCol sh j) (J := .jnJ sh j) (fun a ha => ?_) (expandW_jn EF h1 hj)
      (CF.jn sh j h1 hj) hm.2.2.1 rfl (fun a _ => by rw [show F.fullM M (.jnCol sh j) = M (.jnCol sh j) from rfl,
        CM.jnCol]) hm.2.2.2 rfl (by rw [show F.fullM M (.jnJ sh j) = M (.jnJ sh j) from rfl, CM.jnJ]) hag
    simp only [jnW, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact FO.xs_lt sh j h1 hj
    · exact FO.xs_lt sh 1 le_rfl (by omega)
    · exact FO.xs_lt sh _ hp.1 hp.2
  vn := by
    intro sh n hn
    rw [length_cpn_vns] at hn
    have hv := FO.vn_ok sh n hn
    have hm := mem_vns hn
    obtain ⟨hs1, hs2⟩ := CF.vnState sh n hn
    refine ⟨vnv sh n, (F.vn sh n).2.2.1, vμ sh n, ?_⟩
    rw [F.cpn_vn hn]
    have hdec : vnDec F.roles (F.vnCp sh n) = (0, sh, [((F.vn sh n).2.2.1, true)], F.pos (.vdec sh n)) := by
      rw [vnDec, roles_decoders]
      exact F.decs_vdec hn
    refine ⟨⟨hs1, hs2⟩, ⟨by rw [length_letters]; exact hv.2.2.1, CF.vnLetter sh n hn⟩, by rw [hdec]; exact ⟨rfl, rfl⟩,
      fun x hx e he => ?_, rfl, ?_, ?_, hv.2.2.2.1, fun a ha => ?_⟩
    · rw [hdec]
      rw [F.aug_pos_entry ex hag hm.1 (by rw [lay_P] at hx; exact hx) (by
        show e < wdim F.roles [((F.vn sh n).2.2.1, true)]
        rw [wdim_roles, wd_single, ← roles_dim]; exact he)]
      show M (.vdec sh n) x e = _
      rw [CM.vdec]
      rfl
    · refine nfFill_frame ex (Ccol := .vnCol sh n) (J := .vnJ sh n) (fun a ha => ?_) ?_ (CF.vnTerm sh n hn) hm.2.1 rfl
        (fun a _ => by rw [show F.fullM M (.vnCol sh n) = M (.vnCol sh n) from rfl, CM.vnCol]) hm.2.2 rfl
        (by rw [show F.fullM M (.vnJ sh n) = M (.vnJ sh n) from rfl, CM.vnJ]) hag
      · simp only [vnW, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact FO.xs_lt sh _ hv.1 hv.2.1
        · exact hv.2.2.1
      · simp only [vnW, expandW, wholeWord, ↓reduceIte, List.append_nil]
        rw [EF.str sh _ hv.1 hv.2.1, CF.vnLetter sh n hn, hs2]
    · refine ⟨?_, ?_⟩ <;>
      · show (evenAug (F.parts.shapeWith ex) F.lay).mat M' (F.pos .one) 0 0 = 1
        rw [F.aug_pos_entry ex hag mem_one Nat.zero_lt_one Nat.zero_lt_one]
        show M .one 0 0 = 1
        rw [EM.one]
    · have hz : (evenAug (F.parts.shapeWith ex) F.lay).mat M' F.entRoles.zslot 0 0 = z := by
        rw [ent_zslot, F.aug_pos_entry ex hag mem_zeta Nat.zero_lt_one Nat.zero_lt_one]
        show M .zeta 0 0 = z
        rw [EM.zeta]
      rw [hz]
      rw [lay_P] at ha
      exact CF.vnLink sh n hn a ha
  cover := by
    intro sh p hp hz g h1 hg hm
    rw [lay_N] at hg
    obtain ⟨n, hn, h1', h2'⟩ := FO.vn_cover sh p hp hz g h1 hg hm
    exact ⟨F.vnCp sh n, by rw [cpn_vns]; exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, h1', h2'⟩
  edge := by
    have h1 : (1 : ℕ) ≤ 1 := le_rfl
    have hN : 1 ≤ F.N := FO.N_pos
    refine ⟨rfl, rfl, ?_⟩
    rw [cpn_edgeNF]
    refine nfFill_frame ex (Ccol := .edge) (J := .edgeJ) (fun a ha => ?_) ?_ CF.edge mem_edge rfl (fun a ha => ?_)
      mem_edgeJ rfl (by rw [show F.fullM M .edgeJ = M .edgeJ from rfl, CM.edgeJ]) hag
    · simp only [edgeW, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact FO.xs_lt true 1 h1 hN
      · exact FO.xs_lt false 1 h1 hN
    · simp only [edgeW, expandW, wholeWord, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [EF.str true 1 h1 hN, EF.str false 1 h1 hN]
    · rw [show F.fullM M .edge = M .edge from rfl, EM.edge]
      simp only [edgeM, nfColM, edgeW, dimsOf, List.map_cons, List.map_nil, unflat, List.prod_cons, List.prod_nil,
        mul_one, Nat.div_one, expandI, wholeIdx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [EF.str true 1 h1 hN, EF.str false 1 h1 hN, div_eq_inv_mul]
  modDvd := by rw [lay_N]; exact FO.modDvd

end CertFrame

end SymPlGH.Decision.Even.Exist
