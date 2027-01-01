(* Questo documento fa parte della libreria digitale HELM (http://helm.cs.unibo.it)
   ed è distribuito ai sensi della licenza GNU GPL versione 2
*)

include "canale/albero/nomi_liberi.ma".
include "canale/albero/nomi_ap_legati.ma".
include "canale/notazione/condizione_b.ma".

(* Nomi legati alla portata *************************************************)

definition condizione_b1_sx: 𝕍 → relation2 (𝕍) (𝕋) ≝
           λy,x,T. ∧∧ y ⧸= x & y ϵ ℱT.

interpretation
  "nomi legati alla portata (condizione sinistra)"
  'CondizioneB y = (condizione_b1_sx y).

interpretation
  "nomi legati alla portata (condizione sinistra applicata)"
  'CondizioneBAppl y x T= (condizione_b1_sx y x T).

definition condizione_b1_dx: 𝕍 → relation2 (𝕍) (𝕋) ≝
           λy,x,T. y ⧸= x.

interpretation
  "nomi legati alla portata (condizione destra)"
  'CondizioneB y = (condizione_b1_dx y).

interpretation
  "nomi legati alla portata (condizione destra applicata)"
  'CondizioneBAppl y x T = (condizione_b1_dx y x T).

(* Nota: nomi legati in U diversi da y e con y libero nella portata *)
interpretation
  "nomi legati alla portata (sottoinsieme di nomi)"
  'NomiLegati y U = (ap_legati (condizione_b1_sx y) (condizione_b1_dx y) U).

(* Inversioni di base *******************************************************)

lemma in_ap_legati_1_inv_nabs (T) (x) (y) (z):
      z ϵ ℬ[y]𝛌x.T →
      ∨∨ (∧∧ y ⧸= x & y ϵ ℱT & z = x)
       | (∧∧ y ⧸= x & z ϵ ℬ[y]T).
#T #x #y #z * #H0
elim (subset_rest_inv_gen ???? H0) -H0
[ * /4 width=1 by subset_in_inv_single, and3_intro, or_introl/
| /3 width=1 by or_intror, conj/
]
qed-.

(* Inversioni avanzate ******************************************************)

lemma sestesso_nin_ap_legati_1 (y) (T):
      y ⧸ϵ ℬ[y]T.
#y #T elim T -T
[ #r <ap_legati_refs
  /2 width=3 by subset_nin_inv_empty/
| #x #T #IH
  @subset_nin_or
  @subset_nin_rest [| // ] -IH
  * #Hnyx #_ -T
  /2 width=5 by subset_nin_single/
| #T #V #IHT #IHV <ap_legati_appl
  /2 width=7 by subset_nin_or/
| #T #IH <ap_legati_aabs //
]
qed-.

lemma nin_ap_legati_1_gen (x) (y) (T):
      (x ⧸= y → x ⧸ϵ ℬ[y]T) → x ⧸ϵ ℬ[y]T.
#x #y #T #IH
elim (eq_nome_dec x y) #Nnxy destruct
/2 width=3 by sestesso_nin_ap_legati_1/
qed-.

(* Distruzioni avanzate *****************************************************)

lemma in_ap_legati_1_des_liberi (x1) (x2) (T):
      x1 ϵ ℬ[x2]T → x2 ϵ ℱT.
#x1 #x2 #T elim T -T
[ #r <ap_legati_refs #H0
  elim (subset_nin_inv_empty ?? H0)
| #x #T #IH #H0
  elim (in_ap_legati_1_inv_nabs … H0) -H0
  [ * #Hnx2 #Hx2 #H0 destruct
    /2 width=1 by in_liberi_nabs/
  | * #Hnx2 #Hx1
    /3 width=2 by in_liberi_nabs/
  ]
| #T #V #IHT #IHV * #H0
  /3 width=2 by subset_or_in_dx, subset_or_in_sx/
| #T #IHT #H0
  /2 width=2 by/
]
qed-.
