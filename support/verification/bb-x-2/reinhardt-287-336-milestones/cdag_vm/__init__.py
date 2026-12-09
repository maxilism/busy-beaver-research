# maxilism | CC BY 4.0
"""Standalone Contextual-DAG Register VM runtime and verifier."""

from .ir import DAGPrim, DAGTree, DAGBuilder, RMInstr
from .core import (
    HOME_GUARD,
    Transition,
    VMCoreSpec,
    build_vm_core,
    build_canonical_frame,
    build_clean_booter,
    detect_vm_core,
    encode_tnf_state,
    decode_tnf_state,
    table_to_tnf_line,
    parse_tbl_file,
    parse_tnf_file,
)
from .compiler import CompiledTM, compile_dag
from .verifier import (
    check_core_hw,
    compile_cdag_sim,
    extract_tm_graph,
    verify_decoder_windows,
    verify_lockstep_python,
    verify_lockstep_c99,
    export_rm_prog_for_c99,
)

__all__ = [
    "DAGPrim",
    "DAGTree",
    "DAGBuilder",
    "RMInstr",
    "HOME_GUARD",
    "Transition",
    "VMCoreSpec",
    "build_vm_core",
    "build_canonical_frame",
    "build_clean_booter",
    "detect_vm_core",
    "encode_tnf_state",
    "decode_tnf_state",
    "table_to_tnf_line",
    "parse_tbl_file",
    "parse_tnf_file",
    "CompiledTM",
    "compile_dag",
    "check_core_hw",
    "compile_cdag_sim",
    "extract_tm_graph",
    "verify_decoder_windows",
    "verify_lockstep_python",
    "verify_lockstep_c99",
    "export_rm_prog_for_c99",
]
