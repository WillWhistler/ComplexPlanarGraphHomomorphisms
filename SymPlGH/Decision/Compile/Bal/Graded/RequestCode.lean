module

public import SymPlGH.Decision.Compile.Bal.Graded.Part

/-!
# Membership requests as entries of the grading part

Table 41.format and Section 44.2 ("The certificate"): a certificate of Theorem 44.4 has one membership, with
quantified coefficients, for each instance of each test; the completion adds them. A membership is a map between
two letter lists, given by its tokens (`TM`); the completion lists it among the entries of the grading part as a
*request*, a list of operations of the code type of the entries (`packRequest`), and the sentence reads every
listed request back (`unpackRequest`, `unpackRequest_packRequest`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal

/-- **A membership as a request**: its two letter lists, then its tokens. -/
def packRequest (m : TM) : MemC :=
  (0, 0, m.1) :: (0, 0, m.2.1) :: m.2.2.map fun a => (a.1, a.2.1, [a.2.2])

/-- **The membership of a request.** -/
def unpackRequest (p : MemC) : TM :=
  ((p.getD 0 default).2.2, (p.getD 1 default).2.2, (p.drop 2).map fun a => (a.1, a.2.1, a.2.2.getD 0 0))

@[simp] theorem unpackRequest_packRequest (m : TM) : unpackRequest (packRequest m) = m := by
  obtain ⟨X, Y, ts⟩ := m
  simp only [unpackRequest, packRequest, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
    List.drop_zero, List.map_map]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  conv_rhs => rw [← List.map_id ts]
  exact List.map_congr_left fun a _ => by simp

theorem packRequest_injective : Function.Injective packRequest := fun a b h => by
  rw [← unpackRequest_packRequest a, h, unpackRequest_packRequest]

section Comp

open Primrec

theorem packRequest_primrec : Primrec packRequest := by
  have hm : Primrec fun m : TM => m.2.2.map fun a => (a.1, a.2.1, [a.2.2]) :=
    list_map (snd.comp snd) (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp snd))
      (list_cons.comp (snd.comp (snd.comp snd)) (const [])))).to₂
  exact list_cons.comp (Primrec.pair (const 0) (Primrec.pair (const 0) fst))
    (list_cons.comp (Primrec.pair (const 0) (Primrec.pair (const 0) (fst.comp snd))) hm)

theorem unpackRequest_primrec : Primrec unpackRequest := by
  have h0 : Primrec fun p : MemC => (p.getD 0 default).2.2 :=
    snd.comp (snd.comp (list_getD default |>.comp Primrec.id (const 0)))
  have h1 : Primrec fun p : MemC => (p.getD 1 default).2.2 :=
    snd.comp (snd.comp (list_getD default |>.comp Primrec.id (const 1)))
  have h2 : Primrec fun p : MemC => (p.drop 2).map fun a => (a.1, a.2.1, a.2.2.getD 0 0) :=
    list_map (list_drop.comp (const 2) Primrec.id)
      (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp snd))
        ((list_getD 0).comp (snd.comp (snd.comp snd)) (const 0)))).to₂
  exact Primrec.pair h0 (Primrec.pair h1 h2)

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
